//! A rule whose file is gone (#1713): `opentide deploy` warns about it, and
//! with `--prune` on a `RELEASE` run retires it from the tenants that hold
//! it. The evidence is the run's diff (a deleted rule file, read as the
//! diff's base held it) or deployment state (an `--all` run's shards whose
//! rule no file holds). Each platform's deployer is scripted here and
//! records what it was sent; the connectors' own delete requests are their
//! tests'.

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
use opentide_cli::logging::{Config, LogLayer, subscriber};
use opentide_cli::redact::Redactor;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, Deployer,
    Operation, Platform, RenameCleanup, TenantContext,
};

const GONE: &str = "00000000-0000-4000-8113-000000000001";
const KEPT: &str = "00000000-0000-4000-8113-000000000002";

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

fn sentinel_block(status: &str) -> String {
    format!(
        "  sentinel:\n    status: {status}\n    query: SecurityEvent\n    scheduling:\n      \
         frequency: PT1H\n      lookback: PT1H\n    alert:\n      create_incident: true\n    \
         grouping:\n      event: SingleAlert\n      \
         alert:\n        enabled: false\n"
    )
}

const SPLUNK_SETUP: &str = "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\n";
const ELASTIC_SETUP: &str = "url = \"https://elastic.invalid\"\napi_key = \"$ELASTIC_API_KEY\"\n";
const S1_SETUP: &str = "ssl = true\nurl = \"https://s1.invalid\"\naccount_id = 1001\napi_token = \
     \"$S1_API_TOKEN\"\n";
const DEFENDER_SETUP: &str = "tenant_id = \"contoso-tenant-id\"\nclient_id = \
     \"opentide-app-id\"\nclient_secret = \"$DEFENDER_CLIENT_SECRET\"\n";
const CBC_SETUP: &str = "ssl = true\nurl = \"https://cbc.invalid\"\norg_key = \"ORGKEY01\"\ntoken \
     = \"$CBC_TOKEN\"\nwatchlist = \"opentide\"\n";

/// The variables every tenant above reads.
fn env() -> Env {
    Env::from_pairs(
        [
            "AZURE_CLIENT_SECRET",
            "SPLUNK_TOKEN",
            "ELASTIC_API_KEY",
            "S1_API_TOKEN",
            "DEFENDER_CLIENT_SECRET",
            "CBC_TOKEN",
            "HARFANGLAB_API_TOKEN",
        ]
        .map(|name| (name.to_owned(), "secret".to_owned())),
    )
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

/// Records `uuid` as deployed to `platform`'s tenant `lab` with `id`.
fn record(ws: &Path, platform: &str, uuid: &str, id: &str) {
    let states = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{uuid}.json")),
        format!(
            "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"{platform}\": {{\"lab\": \
             \"{id}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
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

/// `ws` as a repository whose last commit deleted `file` (under the rules
/// folder).
fn deleted_in_last_commit(ws: &Path, file: &str) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "base"]);
    git(ws, &["rm", "-q", &format!("objects/rules/{file}")]);
    git(ws, &["commit", "-q", "-m", "delete"]);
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

/// A RELEASE run's arguments on `platform`: the changed rules, `--prune`
/// as given.
fn release(platform: &str, prune: bool) -> Args {
    Args {
        strategies: vec!["RELEASE".into()],
        platform: Some(platform.to_owned()),
        prune,
        ..Args::default()
    }
}

/// Runs `deploy` with `args` in `ws`.
fn deploy(ws: &Path, args: &Args, registry: &Registry) -> (Sent, String) {
    deploy_in(ws, args, registry, &env())
}

/// [`deploy`], the run's variables *env*.
fn deploy_in(ws: &Path, args: &Args, registry: &Registry, env: &Env) -> (Sent, String) {
    let buffer = Buffer::default();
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
    let never = || false;
    let sent = run(
        args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env,
            cwd: ws,
            proxy: None,
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry,
            lines,
            debug: false,
        },
    );
    let text = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
    (sent, text)
}

/// *run*'s answer and the JSON log lines it wrote.
fn logged<T>(run: impl FnOnce() -> T) -> (T, String) {
    let buffer = Buffer::default();
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: Colour::None,
        },
        Arc::new(Mutex::new(buffer.clone())),
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let answer = tracing::subscriber::with_default(subscriber(layer), run);
    let text = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
    (answer, text)
}

/// The result's value at `key`.
fn value<'a>(sent: &'a Sent, key: &str) -> &'a Json {
    sent.result
        .get(key)
        .unwrap_or_else(|| panic!("no {key} in {:?}", sent.result))
}

fn get<'a>(sent: &'a Sent, key: &str) -> Option<&'a Json> {
    sent.result.get(key)
}

/// The run's warnings.
fn warnings(sent: &Sent) -> Vec<String> {
    sent.result.warnings.clone()
}

/// Each result row: `(id, status, action, retired)`.
fn rows(sent: &Sent) -> Vec<(String, String, Option<String>, bool)> {
    let Some(Json::Array(results)) = get(sent, "results") else {
        return Vec::new();
    };
    results
        .iter()
        .map(|row| {
            (
                row.get("id").and_then(Json::as_str).unwrap().to_owned(),
                row.get("status").and_then(Json::as_str).unwrap().to_owned(),
                row.get("action").and_then(Json::as_str).map(str::to_owned),
                row.get("retired") == Some(&Json::Bool(true)),
            )
        })
        .collect()
}

/// One request a deployer saw.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Seen {
    rule_id: String,
    operation: Operation,
    body: String,
}

/// A deployer that records each request and answers it with the next of
/// `answers` (else done).
struct Recorder {
    id: &'static str,
    answers: Mutex<Vec<Result<(), DeployError>>>,
    seen: Mutex<Vec<Seen>>,
    /// The rename cleanup of each request, in the order of `seen`.
    cleanups: Mutex<Vec<RenameCleanup>>,
    /// Each done delete says the tenant had no such rule (`RULE_GONE`).
    gone: bool,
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
            body: String::from_utf8_lossy(&request.body).into_owned(),
        });
        (self.cleanups.lock().unwrap()).push(request.rename_cleanup.clone());
        let mut answers = self.answers.lock().unwrap();
        let next = if answers.is_empty() {
            Ok(())
        } else {
            answers.remove(0)
        };
        let remote = (request.operation != Operation::Delete).then(|| "77".to_owned());
        let operation = request.operation;
        let gone = self.gone && operation == Operation::Delete;
        Box::pin(async move {
            next.map(|()| {
                let mut done = DeployOutcome::new(remote, operation);
                if gone {
                    done.events
                        .push(DeployEvent::new(opentide_connectors::connector::RULE_GONE));
                }
                done
            })
        })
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
fn recorder(
    platform: &'static str,
    answers: Vec<Result<(), DeployError>>,
) -> (Registry, &'static Recorder) {
    recording(platform, answers, false)
}

/// [`recorder`], each done delete reported gone when *gone*.
fn recording(
    platform: &'static str,
    answers: Vec<Result<(), DeployError>>,
    gone: bool,
) -> (Registry, &'static Recorder) {
    let recorder: &'static Recorder = Box::leak(Box::new(Recorder {
        id: platform,
        answers: Mutex::new(answers),
        seen: Mutex::new(Vec::new()),
        cleanups: Mutex::new(Vec::new()),
        gone,
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Forward(recorder))).unwrap();
    (registry, recorder)
}

/// A Sentinel workspace of two production rules, `gone.yaml` deleted by
/// the last commit.
fn sentinel_push() -> tempfile::TempDir {
    let ws = workspace(
        "sentinel",
        SENTINEL_SETUP,
        &[
            (
                "gone.yaml",
                rule("Gone rule", GONE, &sentinel_block("PRODUCTION")),
            ),
            (
                "kept.yaml",
                rule("Kept rule", KEPT, &sentinel_block("PRODUCTION")),
            ),
        ],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    ws
}

#[test]
fn a_deleted_sentinel_rule_is_retired_by_its_uuid_with_prune() {
    let ws = sentinel_push();
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, stderr) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert_eq!(
        *recorder.seen.lock().unwrap(),
        [Seen {
            rule_id: GONE.into(),
            operation: Operation::Delete,
            body: String::new(),
        }]
    );
    assert_eq!(
        rows(&sent),
        [(
            GONE.to_owned(),
            "deployed".to_owned(),
            Some("delete".to_owned()),
            true
        )]
    );
    assert_eq!(sent.result.status, Status::Completed);
    assert_eq!(sent.result.exit, ExitCode::Success);
    let summary = &sent.result.summary;
    assert!(summary.get("delete") == Some(&Json::Int(1)), "{summary:?}");
    let Json::Array(changes) = value(&sent, "changes") else {
        panic!("changes")
    };
    assert_eq!(changes.len(), 1);
    assert_eq!(changes[0].get("action"), Some(&Json::str("delete")));
    assert_eq!(changes[0].get("retired"), Some(&Json::Bool(true)));
    assert_eq!(changes[0].get("status"), Some(&Json::str("PRODUCTION")));
    assert!(stderr.contains("✓ deleted   Gone rule"), "{stderr}");
}

/// A retirement the connector reports gone (the tenant's own "no such
/// rule", `RULE_GONE`) deleted nothing: `skipped`, already gone, counted
/// A retired rule holds no exclusion on the tenant: its list leaves the
/// record of applied exclusions, and the record with it (exclusions 1.0).
#[test]
fn a_pruned_rule_is_removed_from_the_applied_exclusions() {
    let ws = sentinel_push();
    let path = ws
        .path()
        .join(format!(".opentide/states/exclusions/{GONE}.json"));
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(
        &path,
        format!(
            "{{\"object_uuid\": \"{GONE}\", \"platforms\": {{\"sentinel\": {{\"lab\": [{{\"digest\": \
             \"sha256:{}\", \"expires\": null, \"name\": \"a\", \"source\": \"rule\"}}]}}}}, \
             \"schema\": \"exclusions.state::1.0\"}}\n",
            "a".repeat(64)
        ),
    )
    .unwrap();
    let (registry, _) = recorder("sentinel", Vec::new());
    deploy(ws.path(), &release("sentinel", true), &registry);
    assert!(!path.exists());
}

/// under no `delete`, its recorded id forgotten (#3910).
#[test]
fn a_retirement_the_connector_reports_gone_is_skipped_and_forgotten() {
    let ws = s1_state();
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{KEPT}.json")),
    )
    .unwrap();
    let (registry, _) = recording("sentinel_one", Vec::new(), true);
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, _) = deploy(ws.path(), &args, &registry);
    assert_eq!(
        rows(&sent),
        [(
            GONE.to_owned(),
            "skipped".to_owned(),
            Some("delete".to_owned()),
            true
        )]
    );
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("results")
    };
    assert_eq!(
        results[0].get("reason"),
        Some(&Json::str("already gone from the tenant"))
    );
    let summary = &sent.result.summary;
    assert_eq!(summary.get("delete"), Some(&Json::Int(0)), "{summary:?}");
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{GONE}.json"))
            .exists()
    );
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// On a platform whose connector reports its own "no such rule" as gone, a
/// retirement that fails with `404` met the route's (a wrong address, a
/// proxy): it fails, and is not taken for gone (#3910).
#[test]
fn a_retirement_failed_404_on_a_platform_with_its_own_not_found_fails() {
    let ws = sentinel_push();
    let route = DeployError::rule(
        DeployFailure::new("tenant_refused", "HTTP 404 Not Found").with_status(404),
    );
    let (registry, _) = recorder("sentinel", vec![Err(route)]);
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert_eq!(
        rows(&sent),
        [(
            GONE.to_owned(),
            "failed".to_owned(),
            Some("delete".to_owned()),
            true
        )]
    );
    assert_ne!(sent.result.exit, ExitCode::Success);
}

#[test]
fn without_prune_a_deleted_rule_is_only_warned_about() {
    let ws = sentinel_push();
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel", false), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    assert_eq!(sent.result.status, Status::Skipped);
    // A CI script sees the drift without --prune: nothing was sent.
    assert_eq!(
        value(&sent, "retirable"),
        &Json::Array(vec![Json::object([
            ("platform", Json::str("sentinel")),
            ("tenant", Json::str("lab")),
            ("uuid", Json::str(GONE)),
            ("name", Json::str("Gone rule")),
            ("status", Json::str("PRODUCTION")),
            ("action", Json::str("delete")),
        ])])
    );
    assert!(get(&sent, "results").is_none());
    let warnings = warnings(&sent);
    assert!(
        warnings.iter().any(|warning| warning
            == &format!(
                "1 rule deployed earlier has no rule file any more and is not retired from 1 \
                 tenant: Gone rule ({GONE}); a --strategy RELEASE run with --prune retires it"
            )),
        "{warnings:?}"
    );
}

#[test]
fn prune_needs_a_release_run_and_no_selection() {
    let ws = sentinel_push();
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let mut args = release("sentinel", true);
    args.strategies = vec!["PREVIEW".into()];
    let (sent, _) = deploy(ws.path(), &args, &registry);
    assert_eq!(sent.result.exit, ExitCode::Usage);
    assert_eq!(
        sent.result.message.as_deref(),
        Some("--prune retires rules, which only a --strategy RELEASE run does")
    );
    let mut args = release("sentinel", true);
    args.uuids = vec![KEPT.into()];
    let (sent, _) = deploy(ws.path(), &args, &registry);
    assert_eq!(sent.result.exit, ExitCode::Usage);
    assert!(recorder.seen.lock().unwrap().is_empty());
}

#[test]
fn a_moved_rule_file_is_not_retired() {
    let ws = workspace(
        "sentinel",
        SENTINEL_SETUP,
        &[(
            "old.yaml",
            rule("Moved rule", GONE, &sentinel_block("PRODUCTION")),
        )],
    );
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "base"]);
    git(
        ws.path(),
        &["mv", "objects/rules/old.yaml", "objects/rules/new.yaml"],
    );
    git(ws.path(), &["commit", "-q", "-m", "rename"]);
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    // The rule is deployed under its new file name, never deleted.
    let seen = recorder.seen.lock().unwrap().clone();
    assert_eq!(
        seen.iter()
            .map(|seen| (seen.rule_id.as_str(), seen.operation))
            .collect::<Vec<_>>(),
        [(GONE, Operation::Update)]
    );
    assert!(rows(&sent).iter().all(|row| !row.3), "{:?}", rows(&sent));
}

/// Two Sentinel workspaces of one repository that deploy to one tenant, in the
/// folders *a* and *b* (empty is the top level), each with one
/// rule: `KEPT` in *a*'s `login.yaml`, `GONE` in *b*'s *file*. *change*, given
/// *b*'s rules folder, is the last commit.
fn two_workspaces(
    a: &str,
    (b, file): (&str, &str),
    change: impl FnOnce(&Path),
) -> tempfile::TempDir {
    let top = tempfile::tempdir().unwrap();
    for (at, file, name, uuid) in [(a, "login.yaml", "A rule", KEPT), (b, file, "B rule", GONE)] {
        let root = top.path().join(at);
        let rules = root.join("objects/rules");
        let platforms = root.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&rules).unwrap();
        std::fs::create_dir_all(&platforms).unwrap();
        let one = workspace("sentinel", SENTINEL_SETUP, &[]);
        std::fs::copy(
            one.path()
                .join(".opentide/configurations/platforms/sentinel.toml"),
            platforms.join("sentinel.toml"),
        )
        .unwrap();
        std::fs::write(
            rules.join(file),
            rule(name, uuid, &sentinel_block("PRODUCTION")),
        )
        .unwrap();
    }
    git(top.path(), &["init", "-q"]);
    git(top.path(), &["add", "-A"]);
    git(top.path(), &["commit", "-q", "-m", "base"]);
    change(&top.path().join(b).join("objects/rules"));
    git(top.path(), &["add", "-A"]);
    git(top.path(), &["commit", "-q", "-m", "change"]);
    top
}

/// What `deploy --strategy RELEASE --prune` in *ws* sends.
fn pruned(ws: &Path) -> Vec<(String, Operation)> {
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, stderr) = deploy(ws, &release("sentinel", true), &registry);
    assert_eq!(sent.result.exit, ExitCode::Success, "{stderr}");
    let seen = recorder.seen.lock().unwrap();
    (seen.iter())
        .map(|seen| (seen.rule_id.clone(), seen.operation))
        .collect()
}

/// #5396: a change of one workspace was read as the other's when both have a
/// rule file of that name, and the other's deploy deleted the live rule.
#[test]
fn a_change_of_another_workspace_of_the_repository_deletes_nothing() {
    // Side by side, and each nested in the other.
    for (a, b) in [("a", "b"), ("", "nested"), ("nested", "")] {
        let edited = two_workspaces(a, (b, "login.yaml"), |rules| {
            let path = rules.join("login.yaml");
            let text = std::fs::read_to_string(&path).unwrap();
            std::fs::write(&path, text.replace("B rule", "B rule, edited")).unwrap();
        });
        assert_eq!(pruned(&edited.path().join(a)), [], "edited: {a:?}, {b:?}");
        assert_eq!(
            pruned(&edited.path().join(b)),
            [(GONE.to_owned(), Operation::Update)],
            "edited: {b:?}"
        );
        let deleted = two_workspaces(a, (b, "login.yaml"), |rules| {
            std::fs::remove_file(rules.join("login.yaml")).unwrap();
        });
        assert_eq!(pruned(&deleted.path().join(a)), [], "deleted: {a:?}, {b:?}");
        // The workspace's own deletion is still pruned.
        assert_eq!(
            pruned(&deleted.path().join(b)),
            [(GONE.to_owned(), Operation::Delete)],
            "deleted: {b:?}"
        );
        let renamed = two_workspaces(a, (b, "old.yaml"), |rules| {
            // To the name of a file of `a`.
            std::fs::rename(rules.join("old.yaml"), rules.join("login.yaml")).unwrap();
        });
        assert_eq!(pruned(&renamed.path().join(a)), [], "renamed: {a:?}, {b:?}");
        assert_eq!(
            pruned(&renamed.path().join(b)),
            [(GONE.to_owned(), Operation::Update)],
            "renamed: {b:?}"
        );
    }
}

/// A rule moved to another workspace is live, and that workspace may deploy it
/// to the same tenant: the one it left does not delete it, and says so.
#[test]
fn a_rule_moved_to_another_workspace_is_not_deleted() {
    for (a, b) in [("a", "b"), ("", "nested"), ("nested", "")] {
        for name in ["new.yaml", "login.yaml"] {
            let top = two_workspaces(a, (b, "old.yaml"), |rules| {
                let top = rules
                    .ancestors()
                    .find(|at| at.join(".git").is_dir())
                    .unwrap();
                let to = top.join(a);
                std::fs::rename(rules.join("old.yaml"), to.join("objects/rules").join(name))
                    .unwrap();
            });
            let (registry, recorder) = recorder("sentinel", Vec::new());
            let (sent, _) = deploy(&top.path().join(b), &release("sentinel", true), &registry);
            assert_eq!(*recorder.seen.lock().unwrap(), [], "{a:?}, {b:?}, {name}");
            let at = Path::new(a).join("objects/rules").join(name);
            let said = format!("is now in {} of the repository", at.to_str().unwrap());
            assert!(
                warnings(&sent).iter().any(|it| it.contains(&said)),
                "{:?}",
                warnings(&sent)
            );
            // Over `login.yaml`, the move also deletes the rule that was there.
            let sent = pruned(&top.path().join(a));
            assert!(
                sent.contains(&(GONE.to_owned(), Operation::Update)),
                "{sent:?}"
            );
        }
    }
}

/// The other workspace may name its rules folder as it likes.
#[test]
fn a_rule_moved_to_another_workspaces_own_rules_folder_is_not_deleted() {
    for (a, b) in [("a", "b"), ("nested", ""), ("", "nested")] {
        let top = two_workspaces(a, (b, "old.yaml"), |rules| {
            let top = rules.ancestors().find(|at| at.join(".git").is_dir());
            let root = top.unwrap().join(a);
            std::fs::create_dir(root.join("detections")).unwrap();
            std::fs::write(
                root.join(".opentide/configurations/paths.toml"),
                "[paths.objects]\nrule = \"detections/\"\n",
            )
            .unwrap();
            std::fs::rename(rules.join("old.yaml"), root.join("detections/new.yaml")).unwrap();
        });
        assert_eq!(pruned(&top.path().join(b)), [], "{a:?}, {b:?}");
        assert_eq!(
            pruned(&top.path().join(a)),
            [(GONE.to_owned(), Operation::Update)],
            "{a:?}, {b:?}"
        );
    }
}

/// Two workspaces may each keep a copy of a rule, one for each tenant: the one
/// that deletes its copy retires it, though the same commit edits the other.
/// Where both deploy to one tenant, the rule is the other's too, and stays
/// (#5410).
#[test]
fn a_rule_that_another_workspace_also_keeps_is_still_pruned() {
    let copy = rule("B rule", GONE, &sentinel_block("PRODUCTION"));
    for (same, sent) in [
        (false, vec![(GONE.to_owned(), Operation::Delete)]),
        (true, Vec::new()),
    ] {
        let top = two_workspaces("a", ("b", "login.yaml"), |rules| {
            let a = rules.join("../../../a");
            if !same {
                let setup = a.join(".opentide/configurations/platforms/sentinel.toml");
                let text = std::fs::read_to_string(&setup).unwrap();
                let apart = text.replace("soc-rg", "other-rg");
                assert_ne!(apart, text);
                std::fs::write(&setup, apart).unwrap();
            }
            let ours = a.join("objects/rules/copy.yaml");
            std::fs::write(&ours, &copy).unwrap();
            git(rules, &["add", "-A", ":/"]);
            git(rules, &["commit", "-q", "-m", "copy"]);
            std::fs::write(&ours, copy.replace("B rule", "B rule, edited")).unwrap();
            std::fs::remove_file(rules.join("login.yaml")).unwrap();
        });
        assert_eq!(pruned(&top.path().join("b")), sent, "same tenant: {same}");
    }
}

/// A CI variable that names another repository's checkout makes the diff that
/// one's: a rule it still holds is not deleted for being in no file here.
#[test]
fn a_rule_the_diffs_head_still_holds_is_not_deleted() {
    let edited = |rules: &Path| {
        let path = rules.join("login.yaml");
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::write(&path, text.replace("B rule", "B rule, edited")).unwrap();
    };
    let diffed = two_workspaces("other", ("", "login.yaml"), edited);
    let head = std::fs::read_to_string(diffed.path().join(".git/refs/heads/main")).unwrap();
    let ours = two_workspaces("", ("other", "login.yaml"), edited);
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "push"),
        ("GITHUB_REF", "refs/heads/main"),
        ("GITHUB_WORKSPACE", diffed.path().to_str().unwrap()),
        ("GITHUB_SHA", head.trim()),
    ]);
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let args = release("sentinel", true);
    let (sent, _) = deploy_in(ours.path(), &args, &registry, &env);
    let seen = recorder.seen.lock().unwrap();
    assert!(
        seen.iter().all(|seen| seen.operation != Operation::Delete),
        "{seen:?}"
    );
    assert!(
        warnings(&sent)
            .iter()
            .any(|it| it.contains("is now in objects/rules/login.yaml of the repository")),
        "{:?}",
        warnings(&sent)
    );
}

/// A rule file moved to where deploy does not read it still holds the rule
/// (#4728): a subfolder, a linked one, another case of the suffix, another
/// family's folder. It is never retired, and the run says where it is.
#[test]
fn a_rule_file_moved_out_of_deploys_reach_is_not_retired() {
    for (target, kept) in [
        ("objects/rules/team/gone.yaml", true),
        ("objects/rules/team/deep/gone.yml", true),
        ("objects/rules/linked/gone.yaml", true),
        ("objects/rules/gone.YAML", true),
        ("objects/threats/gone.yaml", true),
        // Out of the objects, or scratch output: the rule has no file.
        ("archive/gone.yaml", false),
        ("objects/rules/team/gone.debug.yaml", false),
        ("objects/rules/team/gone.txt", false),
    ] {
        for prune in [true, false] {
            let ws = sentinel_push();
            git(ws.path(), &["reset", "-q", "--hard", "HEAD~1"]);
            let to = ws.path().join(target);
            std::fs::create_dir_all(ws.path().join("elsewhere")).unwrap();
            std::os::unix::fs::symlink("../../elsewhere", ws.path().join("objects/rules/linked"))
                .unwrap();
            // A link back to the folder it is in is walked once.
            std::os::unix::fs::symlink(".", ws.path().join("objects/rules/loop")).unwrap();
            std::fs::create_dir_all(to.parent().unwrap()).unwrap();
            std::fs::rename(ws.path().join("objects/rules/gone.yaml"), &to).unwrap();
            // Where names that differ in case are one file (macOS), git keeps
            // the name it had: the rule has not moved, and is not retired.
            let moved = !ws.path().join("objects/rules/gone.yaml").exists();
            // A file that names no UUID holds no rule.
            std::fs::create_dir_all(ws.path().join("objects/rules/data")).unwrap();
            std::fs::write(ws.path().join("objects/rules/data/a.yaml"), "a: 1\n").unwrap();
            git(ws.path(), &["add", "-A"]);
            git(ws.path(), &["commit", "-q", "-m", "move"]);
            let (registry, recorder) = recorder("sentinel", Vec::new());
            let (sent, _) = deploy(ws.path(), &release("sentinel", prune), &registry);
            let warned = warnings(&sent);
            let deletes = usize::from(!kept && prune);
            assert_eq!(
                recorder.seen.lock().unwrap().len(),
                deletes,
                "{target}: {warned:?}"
            );
            assert_eq!(
                get(&sent, "retirable").is_some(),
                !kept && !prune,
                "{target}"
            );
            let said = warned.iter().any(|warning| {
                warning.starts_with(&format!(
                    "rule Gone rule ({GONE}) was deployed earlier and is now in {target}, which"
                ))
            });
            assert_eq!(said, kept && moved, "{target}: {warned:?}");
        }
    }
}

/// The same with `--all`, whose evidence is deployment state.
#[test]
fn an_all_run_does_not_retire_a_rule_in_a_subfolder() {
    let ws = s1_state();
    let team = ws.path().join("objects/rules/team");
    std::fs::create_dir_all(&team).unwrap();
    let block = "  sentinel_one:\n    status: PRODUCTION\n";
    let text = rule("Gone rule", GONE, block).replace(GONE, &GONE.to_uppercase());
    std::fs::write(team.join("gone.yaml"), text).unwrap();
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, _) = deploy(ws.path(), &args, &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    let shard = format!(".opentide/states/deployment/{GONE}.json");
    assert!(ws.path().join(shard).exists());
    let warned = warnings(&sent);
    assert!(
        warned
            .iter()
            .any(|warning| warning.contains("is now in objects/rules/team/gone.yaml")),
        "{warned:?}"
    );
}

/// Removes `file` from the work tree of `ws` as a sparse checkout does.
fn left_out(ws: &Path, file: &str) {
    git(ws, &["update-index", "--skip-worktree", file]);
    std::fs::remove_file(ws.join(file)).unwrap();
}

/// What a `--all` run of the workspace `ws` deletes, and its warnings. A run
/// without `--prune` finds the same rules to retire.
fn all_run(ws: &Path) -> (usize, Vec<String>) {
    let mut args = release("sentinel_one", false);
    args.all = true;
    let (registry, _) = recorder("sentinel_one", Vec::new());
    let (sent, _) = deploy(ws, &args, &registry);
    let retirable = get(&sent, "retirable").is_some();
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    args.prune = true;
    let (sent, _) = deploy(ws, &args, &registry);
    let deletes = recorder.seen.lock().unwrap().len();
    assert_eq!(retirable, deletes > 0, "{:?}", warnings(&sent));
    (deletes, warnings(&sent))
}

/// The commit still holds the rule of a file the work tree lacks (#4729),
/// wherever deploy or its walk would find the file: a sparse checkout left it
/// out (its index marks it, lists only its folder, or does not list it), or
/// nobody committed its deletion. The run names the file.
#[test]
fn a_rule_only_the_checked_out_commit_holds_is_not_retired() {
    use std::os::unix::fs::symlink;
    let block = "  sentinel_one:\n    status: PRODUCTION\n";
    let team = "objects/rules/team/gone.yaml";
    let top = "objects/rules/gone.yaml";
    for (case, file) in [
        ("marked", top),
        ("marked", team),
        ("marked", "objects/rules/gone.YAML"),
        ("marked", "objects/threats/gone.yaml"),
        ("marked", "shared/gone.yaml"),
        ("sparse index", team),
        ("not listed", top),
        ("removed", top),
    ] {
        let ws = s1_state();
        let path = ws.path().join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, rule("Gone rule", GONE, block)).unwrap();
        // Reached through a linked folder that stays in the work tree.
        std::fs::create_dir_all(ws.path().join("shared")).unwrap();
        std::fs::write(ws.path().join("shared/notes.txt"), "").unwrap();
        symlink("../../shared", ws.path().join("objects/rules/linked")).unwrap();
        committed(ws.path());
        assert_eq!(all_run(ws.path()).0, 0, "{file} is there");
        match case {
            "marked" => left_out(ws.path(), file),
            "sparse index" => {
                // The files directly in objects/rules, but not `team`.
                let set = "sparse-checkout set --cone --sparse-index objects/rules/none shared \
                           .opentide";
                git(ws.path(), &set.split_whitespace().collect::<Vec<_>>());
                assert!(!path.exists());
            }
            "not listed" => git(ws.path(), &["rm", "-q", file]),
            _ => std::fs::remove_file(&path).unwrap(),
        }
        let (deletes, warned) = all_run(ws.path());
        assert_eq!(deletes, 0, "{case} {file}: {warned:?}");
        let said = format!(
            "rule {GONE} ({GONE}) was deployed earlier, and the checked-out commit holds its \
             file {file}, which is not in the work tree"
        );
        assert!(
            warned.iter().any(|warning| warning.starts_with(&said)),
            "{case} {file}: {warned:?}"
        );
        // Once the deletion is committed, the rule is retired.
        if case == "removed" {
            git(ws.path(), &["commit", "-q", "-a", "-m", "delete"]);
            assert_eq!(all_run(ws.path()).0, 1);
        }
    }
}

/// What a file the work tree lacks holds is not always known: a partial clone
/// lacks it, it is a link out of the commit, or it is no YAML. Nothing is
/// retired then, and the run names the file; one that is no rule's stops
/// nothing.
#[test]
fn a_left_out_file_of_unknown_content_stops_every_retirement() {
    use std::os::unix::fs::symlink;
    let top = "objects/rules/a.yaml";
    let pointer = "version https://git-lfs.github.com/spec/v1\noid sha256:00\nsize 1\n";
    let utf16: Vec<u8> = (rule("Gone rule", GONE, "").encode_utf16())
        .flat_map(u16::to_le_bytes)
        .collect();
    for (file, bytes, link, stops) in [
        (top, pointer.as_bytes(), "", true),
        (top, &utf16[..], "", true),
        ("objects/threats/a.yaml", pointer.as_bytes(), "", true),
        ("objects/threats/a.yaml", b"- a", "", true),
        ("objects/rules/team/a.yaml", &utf16[..], "", true),
        ("objects/rules/a.YAML", pointer.as_bytes(), "", true),
        (top, b"", "../../elsewhere.yaml", true),
        ("objects/rules/shared", b"", "../../elsewhere", true),
        ("objects/rules/shared", b"", "../../objects", true),
        ("objects/rules/README.md", b"", "../../README.md", false),
        (top, b"", "../../README.md", true),
        ("objects/rules/a.txt", pointer.as_bytes(), "", false),
        ("objects/rules/team/a.yaml", b"{{ range }}", "", false),
        ("archive/a.yaml", pointer.as_bytes(), "", false),
    ] {
        let ws = s1_state();
        std::fs::write(ws.path().join("README.md"), "read me").unwrap();
        let path = ws.path().join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        if link.is_empty() {
            std::fs::write(&path, bytes).unwrap();
        } else {
            symlink(link, &path).unwrap();
        }
        committed(ws.path());
        left_out(ws.path(), file);
        let (deletes, warned) = all_run(ws.path());
        let case = format!("{file} {link}: {warned:?}");
        assert_eq!(deletes, usize::from(!stops), "{case}");
        let said = format!("1 object file could not be read ({file})");
        assert_eq!(warned.iter().any(|w| w.contains(&said)), stops, "{case}");
    }
}

/// A partial clone lacks the content of what it leaves out, and one that
/// lacks a tree says so.
#[test]
fn a_partial_clone_that_lacks_a_left_out_file_retires_nothing() {
    let block = "  sentinel_one:\n    status: PRODUCTION\n";
    let file = "objects/rules/gone.yaml";
    for (object, said) in [
        (
            file,
            "1 object file could not be read (objects/rules/gone.yaml)",
        ),
        ("objects", "the checked-out commit could not be read"),
    ] {
        let ws = s1_state();
        std::fs::write(ws.path().join(file), rule("Gone rule", GONE, block)).unwrap();
        committed(ws.path());
        left_out(ws.path(), file);
        let id = std::process::Command::new("git")
            .args(["rev-parse", &format!("HEAD:{object}")])
            .current_dir(ws.path())
            .output()
            .unwrap();
        let id = String::from_utf8(id.stdout).unwrap();
        let (folder, name) = id.trim().split_at(2);
        let object = ws.path().join(".git/objects").join(folder).join(name);
        std::fs::remove_file(object).unwrap();
        let (deletes, warned) = all_run(ws.path());
        assert_eq!(deletes, 0, "{warned:?}");
        assert!(warned.iter().any(|w| w.contains(said)), "{warned:?}");
    }
}

/// The rules folder may be in another repository than the workspace: a
/// submodule, or where a link leads. That one's commit counts, and a submodule
/// that is not checked out may hold any rule.
#[test]
fn a_rule_another_repositorys_commit_holds_is_not_retired() {
    use std::os::unix::fs::symlink;
    let block = "  sentinel_one:\n    status: PRODUCTION\n";
    for case in [
        "submodule",
        "linked",
        "not checked out",
        "linked, not checked out",
    ] {
        let ws = s1_state();
        let elsewhere = tempfile::tempdir().unwrap();
        let team = ws.path().join("objects/rules/team");
        let repository = match case {
            "linked" => elsewhere.path().to_path_buf(),
            "linked, not checked out" => ws.path().join("shared"),
            _ => team.clone(),
        };
        std::fs::create_dir_all(&repository).unwrap();
        std::fs::write(repository.join("gone.yaml"), rule("Gone rule", GONE, block)).unwrap();
        committed(&repository);
        if case.starts_with("linked") {
            symlink(&repository, &team).unwrap();
        }
        // The submodule's entry; git warns that no .gitmodules names it.
        committed(ws.path());
        assert_eq!(all_run(ws.path()).0, 0, "{case}");
        left_out(&repository, "gone.yaml");
        let said = if case.ends_with("not checked out") {
            std::fs::remove_dir_all(repository.join(".git")).unwrap();
            "1 object file could not be read ("
        } else {
            "the checked-out commit holds its file "
        };
        let (deletes, warned) = all_run(ws.path());
        assert_eq!(deletes, 0, "{case}: {warned:?}");
        assert!(
            warned.iter().any(|w| w.contains(said)),
            "{case}: {warned:?}"
        );
        if !case.ends_with("not checked out") {
            git(
                &repository,
                &["update-index", "--no-skip-worktree", "gone.yaml"],
            );
            git(&repository, &["commit", "-q", "-a", "-m", "delete"]);
            assert_eq!(all_run(ws.path()).0, 1, "{case}");
        }
    }
}

/// A checkout whose commit does not read says nothing about deleted rules.
/// One without a commit yet holds none.
#[test]
fn a_checkout_whose_head_does_not_read_retires_nothing() {
    for (file, text, deletes) in [
        (".git/HEAD", "ref: refs/heads/.invalid\n", 0),
        (".git/HEAD", "0123456789012345678901234567890123456789\n", 0),
        (".git/refs/heads/main", "", 0),
        (".git/HEAD", "ref: refs/heads/unborn\n", 1),
        // A linked worktree whose repository is elsewhere.
        (".git", "gitdir: /nowhere/.git/worktrees/w\n", 0),
    ] {
        let ws = s1_state();
        committed(ws.path());
        if file == ".git" {
            std::fs::remove_dir_all(ws.path().join(file)).unwrap();
        }
        std::fs::write(ws.path().join(file), text).unwrap();
        let (deleted, warned) = all_run(ws.path());
        assert_eq!(deleted, deletes, "{file} {text}: {warned:?}");
        let said = (warned.iter()).any(|w| w.contains("the checked-out commit could not be read"));
        assert_eq!(said, deletes == 0, "{file} {text}: {warned:?}");
    }
}

/// A name that is not UTF-8 is looked for as it is.
#[cfg(target_os = "linux")]
#[test]
fn a_file_whose_name_is_not_utf8_is_not_left_out() {
    use std::os::unix::ffi::OsStrExt;
    let ws = s1_state();
    let name = std::ffi::OsStr::from_bytes(b"caf\xe9");
    let data = ws.path().join("objects/rules/data");
    std::fs::create_dir_all(data.join("d")).unwrap();
    std::os::unix::fs::symlink("d", data.join(name)).unwrap();
    committed(ws.path());
    let (deletes, warned) = all_run(ws.path());
    assert_eq!(deletes, 1, "{warned:?}");
}

/// A file that is in the work tree speaks for itself, whatever the index says.
#[test]
fn a_file_in_the_work_tree_that_holds_another_rule_now_is_read_there() {
    const OTHER: &str = "00000000-0000-4000-8113-0000000000ff";
    let file = "objects/rules/gone.yaml";
    let ws = s1_state();
    let path = ws.path().join(file);
    let block = "  sentinel_one:\n    status: DESIGN\n";
    std::fs::write(&path, rule("Gone rule", GONE, block)).unwrap();
    committed(ws.path());
    left_out(ws.path(), file);
    std::fs::write(&path, rule("Other", OTHER, block)).unwrap();
    assert_eq!(all_run(ws.path()).0, 1);
}

/// A push's run too: it deleted one file of the rule, and the checkout leaves
/// out another.
#[test]
fn a_deleted_file_whose_rule_a_left_out_one_holds_is_not_retired() {
    let ws = sentinel_push();
    git(ws.path(), &["reset", "-q", "--hard", "HEAD~1"]);
    let rules = ws.path().join("objects/rules");
    std::fs::copy(rules.join("gone.yaml"), rules.join("copy.yaml")).unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "copy"]);
    git(ws.path(), &["rm", "-q", "objects/rules/gone.yaml"]);
    git(ws.path(), &["commit", "-q", "-m", "delete"]);
    let copy = "objects/rules/copy.yaml";
    left_out(ws.path(), copy);
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    let warned = warnings(&sent);
    let said = format!("the checked-out commit holds its file {copy}");
    assert!(
        warned.iter().any(|warning| warning.contains(&said)),
        "{warned:?}"
    );
}

/// Scratch output is no rule: committing it plans nothing (#4730), and its
/// deletion retires nothing.
#[test]
fn a_committed_debug_file_is_no_rule_of_the_run() {
    for deleted in [false, true] {
        let ws = sentinel_push();
        git(ws.path(), &["reset", "-q", "--hard", "HEAD~1"]);
        let debug = ws.path().join("objects/rules/x.debug.yaml");
        std::fs::write(&debug, rule("Debug", GONE, &sentinel_block("PRODUCTION"))).unwrap();
        if deleted {
            std::fs::remove_file(ws.path().join("objects/rules/gone.yaml")).unwrap();
            git(ws.path(), &["add", "-A"]);
            git(ws.path(), &["commit", "-q", "-m", "debug only"]);
            std::fs::remove_file(&debug).unwrap();
        }
        git(ws.path(), &["add", "-A"]);
        git(ws.path(), &["commit", "-q", "-m", "change"]);
        let (registry, recorder) = recorder("sentinel", Vec::new());
        let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
        assert!(recorder.seen.lock().unwrap().is_empty());
        assert!(rows(&sent).is_empty(), "{:?}", rows(&sent));
    }
}

/// What a file deploy does not read holds is not known when it does not parse,
/// mistypes its UUID or is a broken link: nothing is retired, and the warning
/// names it. A file that is no rule's stops nothing.
#[test]
fn a_file_that_may_hold_the_rule_stops_every_retirement() {
    let block = sentinel_block("PRODUCTION");
    let typo = rule("Gone rule", "00000000-0000-4000-8113-00000000000", &block);
    let number = rule("Gone rule", "17", &block);
    let template = rule("Template", "<uuid>", &block);
    let link = |to: &str| format!("-> {to}");
    for (file, text, stops) in [
        (
            "objects/rules/team/a.yaml",
            format!("name: [\n{typo}"),
            true,
        ),
        ("objects/rules/team/a.yaml", typo.clone(), true),
        ("objects/rules/team/a.yaml", number, true),
        ("objects/rules/typo.yaml", typo, true),
        ("objects/rules/shared", link("../../missing/rules"), true),
        (
            "objects/rules/team/a.yaml",
            link("../../../missing.yaml"),
            true,
        ),
        ("objects/rules/a.yaml", link("../../missing.yaml"), true),
        ("objects/rules/template.yaml", template.clone(), false),
        ("objects/rules/team/a.yaml", template, false),
        ("objects/rules/team/a.yaml", "uuid: 17\n".into(), false),
        (
            "objects/rules/team/a.yaml",
            "a: 1\n---\nb: 2\n".into(),
            false,
        ),
        ("objects/rules/team/a.yaml", "{{ range }}\n".into(), false),
        ("objects/rules/team/a.txt", "name: [\n".into(), false),
    ] {
        let ws = sentinel_push();
        let path = ws.path().join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        match text.strip_prefix("-> ") {
            Some(to) => std::os::unix::fs::symlink(to, &path).unwrap(),
            None => std::fs::write(&path, &text).unwrap(),
        }
        let (registry, recorder) = recorder("sentinel", Vec::new());
        let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
        let warned = warnings(&sent);
        let deletes = usize::from(!stops);
        assert_eq!(
            recorder.seen.lock().unwrap().len(),
            deletes,
            "{file} {text}: {warned:?}"
        );
        let said = format!(
            "1 rule deployed earlier has no rule file, but 1 object file could not be read ({file})"
        );
        let said = warned.iter().any(|warning| warning.starts_with(&said));
        assert_eq!(said, stops, "{file} {text}: {warned:?}");
    }
}

/// A link that leads out of the workspace to more than the walk lists is not
/// read whole, so what it holds is not known.
#[test]
fn a_link_to_a_large_tree_is_bounded() {
    let large = tempfile::tempdir().unwrap();
    for n in 0..20_001 {
        std::fs::write(large.path().join(format!("{n}.txt")), "").unwrap();
    }
    let ws = sentinel_push();
    std::os::unix::fs::symlink(large.path(), ws.path().join("objects/rules/large")).unwrap();
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    let warned = warnings(&sent);
    assert!(
        warned
            .iter()
            .any(|warning| warning.contains("(objects/rules/large)")),
        "{warned:?}"
    );
}

/// A file deleted where deploy did not read it does not say that opentide
/// deployed its rule: an import nobody deployed has the UUID of the tenant's
/// own rule. Deployment state says so; without it the run only warns.
#[test]
fn a_file_deleted_where_deploy_does_not_read_it_needs_deployment_state() {
    let pushed = |platform: &'static str, setup: &str, file: &str, text: String, id: bool| {
        let ws = workspace(platform, setup, &[]);
        let path = ws.path().join("objects/rules").join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
        if id {
            record(ws.path(), platform, GONE, "42");
        }
        deleted_in_last_commit(ws.path(), file);
        let (registry, recorder) = recorder(platform, Vec::new());
        let (sent, _) = deploy(ws.path(), &release(platform, true), &registry);
        let seen = recorder.seen.lock().unwrap().clone();
        (seen, warnings(&sent))
    };
    let sentinel = rule("Gone rule", GONE, &sentinel_block("PRODUCTION"));
    for (file, text, warns) in [
        ("team/gone.yaml", sentinel.clone(), true),
        ("team/gone.YML", sentinel.clone(), true),
        ("gone.YAML", sentinel, true),
        ("team/data.yaml", "a: 1\n".into(), false),
    ] {
        let (seen, warned) = pushed("sentinel", SENTINEL_SETUP, file, text, false);
        assert!(seen.is_empty(), "{file}");
        let said = format!("the deleted file of rule Gone rule ({GONE}) was where deploy does not");
        assert_eq!(
            warned.iter().any(|w| w.starts_with(&said)),
            warns,
            "{file}: {warned:?}"
        );
        assert!(
            !warned.iter().any(|w| w.contains("names no rule UUID")),
            "{warned:?}"
        );
    }
    let s1 = rule(
        "Gone rule",
        GONE,
        "  sentinel_one:\n    status: PRODUCTION\n",
    );
    let (seen, _) = pushed("sentinel_one", S1_SETUP, "team/gone.yaml", s1, true);
    assert_eq!(seen.len(), 1);
    assert_eq!(
        (seen[0].rule_id.as_str(), seen[0].operation),
        ("42", Operation::Delete)
    );
}

/// Deletes a rule whose *platform* block is *block*, `STATUS` in it replaced
/// by *status*, in a workspace with a staging tenant `lab` and a `RELEASE`
/// tenant `production`, `[promotion]` on or off, and prunes. The tenants of
/// the run's rows, and whether each delete spares an unmarked saved search.
fn pruned_across_tenants(
    (platform, setup, block): (&'static str, &str, &str),
    promotion: bool,
    status: &str,
) -> Vec<String> {
    pruned_beside((platform, setup, block), promotion, status, None).tenants
}

/// What a run that prunes did: the tenants of its rows, the deletes sent, and
/// its warnings.
struct Pruned {
    tenants: Vec<String>,
    deletes: usize,
    /// The rename cleanup of each delete, in the order sent.
    cleanups: Vec<RenameCleanup>,
    warnings: Vec<String>,
}

/// [`pruned_across_tenants`] beside an inflight id record of the rule whose
/// text is *record*.
fn pruned_beside(
    (platform, setup, block): (&'static str, &str, &str),
    promotion: bool,
    status: &str,
    record: Option<&str>,
) -> Pruned {
    let block = block.replace("STATUS", status);
    let ws = workspace(
        platform,
        setup,
        &[("gone.yaml", rule("Gone rule", GONE, &block))],
    );
    let configurations = ws.path().join(".opentide/configurations");
    let config = configurations.join(format!("platforms/{platform}.toml"));
    let text = std::fs::read_to_string(&config).unwrap();
    let staging = text.replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]");
    assert_ne!(staging, text);
    let production = format!(
        "\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\n{setup}"
    );
    std::fs::write(&config, staging + &production).unwrap();
    std::fs::write(
        configurations.join("deployment.toml"),
        format!("[promotion]\nenabled = {promotion}\npromotion_target = \"PRODUCTION\"\n"),
    )
    .unwrap();
    if let Some(record) = record {
        let folder = ws.path().join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join(format!("{GONE}.json")), record).unwrap();
    }
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder(platform, Vec::new());
    let (sent, _) = deploy(ws.path(), &release(platform, true), &registry);
    let tenants = match get(&sent, "changes") {
        Some(Json::Array(changes)) => changes
            .iter()
            .filter_map(|change| change.get("tenant")?.as_str().map(str::to_owned))
            .collect(),
        _ => Vec::new(),
    };
    let deletes = recorder.seen.lock().unwrap().len();
    Pruned {
        tenants,
        deletes,
        cleanups: recorder.cleanups.lock().unwrap().clone(),
        warnings: warnings(&sent),
    }
}

/// #4794: the delete sent again when a retired rule's file goes leaves the
/// copy another open pull request staged, which the inflight id record binds:
/// on a tenant that takes only staging under any name, on one that accepts
/// `RELEASE` at the address the delete goes to. A merged change's copy goes,
/// and with a record that does not read the staging tenant's retirement fails.
#[test]
fn a_retired_rules_delete_leaves_the_copy_an_open_change_staged() {
    let elastic = ("elastic", ELASTIC_SETUP, "  elastic:\n    status: STATUS\n");
    let query = "  splunk:\n    status: STATUS\n    query: index=main\n";
    let splunk = ("splunk", SPLUNK_SETUP, query);
    let record = |platform: &str, tenant: &str, address: &str, merged: &str| {
        format!(
            "{{\"changes\": {{\"{platform}\": {{\"{tenant}\": [{{{merged}\"number\": 42, \
             \"platform\": \"github\", \"recorded_at\": \"2026-12-24T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/42\", \"version\": 1}}]}}}}, \"object_uuid\": \"{GONE}\", \
             \"platforms\": {{\"{platform}\": {{\"{tenant}\": \"{address}\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        )
    };
    let merged = "\"merged\": true, ";
    let both = &["lab", "production"][..];
    for (platform, record, sent, left) in [
        (
            elastic,
            record("elastic", "lab", GONE, ""),
            &both[1..],
            Some("lab"),
        ),
        (
            splunk,
            record("splunk", "lab", "Gone rule", ""),
            &both[1..],
            Some("lab"),
        ),
        (
            splunk,
            record("splunk", "lab", "Renamed", ""),
            &both[1..],
            Some("lab"),
        ),
        (elastic, record("elastic", "lab", GONE, merged), both, None),
        (
            elastic,
            record("elastic", "production", GONE, ""),
            &both[..1],
            Some("production"),
        ),
        (
            splunk,
            record("splunk", "production", "Renamed", ""),
            both,
            None,
        ),
        // Planned on `lab`, where it then fails.
        (elastic, "{".to_owned(), both, None),
    ] {
        let case = format!("{} {record}", platform.0);
        let run = pruned_beside(platform, true, "REMOVED", Some(&record));
        assert_eq!(run.tenants, sent, "{case}");
        let deletes = if record == "{" { 1 } else { sent.len() };
        assert_eq!(run.deletes, deletes, "{case}");
        let kept: Vec<&String> = (run.warnings.iter())
            .filter(|warning| warning.contains("https://github.com/o/r/pull/42, which is open"))
            .collect();
        assert_eq!(
            kept.len(),
            usize::from(left.is_some()),
            "{case}: {:?}",
            run.warnings
        );
        if let Some(tenant) = left {
            assert!(kept[0].contains(&format!("tenant {tenant:?}")), "{kept:?}");
        }
    }
}

/// #4709: the production job deploys a rule under the status `[promotion]`
/// moves it to, before the file says so, so a job that failed left the rule
/// on the production tenant and the file at its earlier status, one that
/// deploys nowhere (`DESIGN`) included. Deleted then, the rule is retired on
/// production too.
#[test]
fn a_deleted_rule_whose_promotion_was_never_written_is_retired_on_production_too() {
    let elastic = ("elastic", ELASTIC_SETUP, "  elastic:\n    status: STATUS\n");
    let query = "  splunk:\n    status: STATUS\n    query: index=main\n";
    let splunk = ("splunk", SPLUNK_SETUP, query);
    for platform in [elastic, splunk] {
        for (promotion, status, retired) in [
            (true, "STAGING", &["lab", "production"][..]),
            (false, "STAGING", &["lab"]),
            (true, "PRODUCTION", &["production"]),
            (true, "DESIGN", &["production"]),
            (false, "DESIGN", &[]),
            // Its own delete is sent again, in case it failed (#4719).
            (true, "REMOVED", &["lab", "production"]),
            (true, "UNNAMED", &[]),
        ] {
            let tenants = pruned_across_tenants(platform, promotion, status);
            assert_eq!(tenants, retired, "{} {promotion} {status}", platform.0);
        }
    }
}

/// A HarfangLab Sigma rule is retired where its promoted status deployed it,
/// by its uuid; a YARA file's id is the tenant's, so state alone says so.
#[test]
fn a_deleted_yara_rule_is_not_looked_for_where_only_its_promoted_status_reaches() {
    let setup = "url = \"hl.invalid\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
                 yara_source_id = \"y\"\nsigma_source_id = \"s\"\n";
    for (kind, retired) in [
        (
            "sigma:\n      condition: selection\n",
            &["lab", "production"][..],
        ),
        ("yara: 'rule gone { condition: true }'\n", &["lab"]),
    ] {
        let block = format!("  harfanglab:\n    status: STATUS\n    {kind}");
        let tenants = pruned_across_tenants(("harfanglab", setup, &block), true, "STAGING");
        assert_eq!(tenants, retired, "{kind}");
    }
}

/// A Splunk that holds, under the deleted rule's name, a saved search that
/// is not the rule's, and left it.
struct Leaves;

impl Platform for Leaves {
    fn id(&self) -> &'static str {
        "splunk"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

impl Deployer for Leaves {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        use opentide_connectors::connector::{DeployWarning, RULE_GONE};
        let left = DeployWarning::new(opentide_connectors::splunk::NOT_THE_RULES, "left: why");
        let done = DeployOutcome::new(None, request.operation)
            .with_warnings(vec![left])
            .with_events(vec![DeployEvent::new(RULE_GONE)]);
        Box::pin(async move { Ok(done) })
    }
}

/// A saved search that was left is still on the tenant: the row says why it
/// was left, never "already gone", for a deleted file as for a status that
/// deletes the rule (#4709).
#[test]
fn a_saved_search_that_is_not_the_rules_is_skipped_with_why() {
    for (status, deleted) in [("PRODUCTION", true), ("REMOVED", false)] {
        let block = format!("  splunk:\n    status: {status}\n    query: index=main\n");
        let file = ("gone.yaml", rule("Gone search", GONE, &block));
        let ws = workspace("splunk", SPLUNK_SETUP, &[file]);
        if deleted {
            deleted_in_last_commit(ws.path(), "gone.yaml");
        }
        let mut registry = Registry::new();
        registry.register(Box::new(Leaves)).unwrap();
        let mut args = release("splunk", true);
        args.all = !deleted;
        args.keep_deprecated = Some(true);
        let (sent, _) = deploy(ws.path(), &args, &registry);
        let Some(Json::Array(results)) = get(&sent, "results") else {
            panic!("{status}: no results")
        };
        assert_eq!(results.len(), 1, "{status}");
        assert_eq!(results[0].get("status"), Some(&Json::str("skipped")));
        assert_eq!(results[0].get("reason"), Some(&Json::str("left: why")));
        // The raised warning is the run's, on both paths.
        let warned = warnings(&sent);
        let said = warned
            .iter()
            .any(|w| w == "Some rules reported deployment warnings");
        assert!(said, "{status}: {warned:?}");
    }
}

/// Without `--prune`, a rule at a status that deploys nowhere is only one
/// that may be on production, and the warning says no more.
#[test]
fn without_prune_a_deleted_design_rule_may_have_been_deployed() {
    for (status, said) in [
        (
            "DESIGN",
            "1 rule that may have been deployed has no rule file",
        ),
        ("PRODUCTION", "1 rule deployed earlier has no rule file"),
    ] {
        let block = sentinel_block(status);
        let file = ("gone.yaml", rule("Gone rule", GONE, &block));
        let ws = workspace("sentinel", SENTINEL_SETUP, &[file]);
        deleted_in_last_commit(ws.path(), "gone.yaml");
        let (registry, _) = recorder("sentinel", Vec::new());
        let (sent, _) = deploy(ws.path(), &release("sentinel", false), &registry);
        let warned = warnings(&sent);
        assert!(warned.iter().any(|w| w.starts_with(said)), "{warned:?}");
    }
}

/// Carbon Black Cloud's report is removed by hand: a deleted rule that was
/// never deployed asks for nothing, a staged one says so on both tenants.
#[test]
fn a_deleted_design_rule_asks_for_no_carbon_black_cloud_removal() {
    let setup = "url = \"cb.invalid\"\norg_key = \"ORG\"\ntoken = \"$CB_TOKEN\"\n";
    let block = "  carbon_black_cloud:\n    status: STATUS\n    query: process_name:a\n";
    let platform = ("carbon_black_cloud", setup, block);
    assert_eq!(pruned_across_tenants(platform, true, "DESIGN"), [""; 0]);
    let staged = pruned_across_tenants(platform, true, "STAGING");
    assert_eq!(staged, ["lab", "production"]);
}

#[test]
fn a_rule_never_deployed_is_left_alone() {
    for status in ["DESIGN", "UNNAMED"] {
        let ws = workspace(
            "sentinel",
            SENTINEL_SETUP,
            &[(
                "gone.yaml",
                rule("Gone rule", GONE, &sentinel_block(status)),
            )],
        );
        // With promotion on, a merged `DESIGN` rule may be on production.
        let deployment = ws.path().join(".opentide/configurations/deployment.toml");
        std::fs::write(deployment, "[promotion]\nenabled = false\n").unwrap();
        deleted_in_last_commit(ws.path(), "gone.yaml");
        let (registry, recorder) = recorder("sentinel", Vec::new());
        let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
        assert!(recorder.seen.lock().unwrap().is_empty(), "{status}");
        assert!(rows(&sent).is_empty(), "{status}");
    }
}

#[test]
fn an_unreadable_rule_file_stops_every_retirement() {
    let ws = sentinel_push();
    // Another rule file that does not load: its rule would look deleted.
    std::fs::write(ws.path().join("objects/rules/broken.yaml"), "name: [\n").unwrap();
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    assert!(
        warnings(&sent).iter().any(|warning| warning.starts_with(
            "1 rule deployed earlier has no rule file, but 1 object file could not be read"
        )),
        "{:?}",
        warnings(&sent)
    );
}

#[test]
fn a_deleted_splunk_rule_is_retired_by_its_name_and_marked_uuid() {
    let block = "  splunk:\n    status: PRODUCTION\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        SPLUNK_SETUP,
        &[("gone.yaml", rule("Gone search", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder("splunk", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("splunk", true), &registry);
    assert_eq!(
        *recorder.seen.lock().unwrap(),
        [Seen {
            rule_id: "Gone search".into(),
            operation: Operation::Delete,
            body: format!(
                "{{\"description\":\"Gone search detects it.\\n\\nopentide rule {GONE}\"}}"
            ),
        }]
    );
    assert_eq!(rows(&sent)[0].1, "deployed");
    assert!(rows(&sent)[0].3);
}

/// #1894: a retirement the connector fails with a code of its own (Splunk's
/// `splunk_renamed_search_not_deleted`) keeps that code in the row's error.
#[test]
fn a_retirement_failed_with_its_own_code_keeps_it_in_the_row() {
    let block = "  splunk:\n    status: PRODUCTION\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        SPLUNK_SETUP,
        &[("gone.yaml", rule("Gone search", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let cleanup = DeployError::rule(DeployFailure::new(
        "splunk_renamed_search_not_deleted",
        "saved search \"Gone search\" was deleted (or already absent), but \"Old search\" \
         could not be deleted",
    ));
    let (registry, _) = recorder("splunk", vec![Err(cleanup)]);
    let (sent, _) = deploy(ws.path(), &release("splunk", true), &registry);
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("results")
    };
    assert_eq!(results[0].get("status"), Some(&Json::str("failed")));
    let error = results[0]
        .get("error")
        .and_then(Json::as_str)
        .unwrap_or_default();
    assert!(
        error.starts_with("splunk_renamed_search_not_deleted: saved search \"Gone search\""),
        "{error}"
    );
}

/// A retirement refused with the generic `tenant_refused` (not a 404, and
/// not Defender) reads as the tenant's message, with no code before it.
#[test]
fn a_retirement_refused_with_no_code_of_its_own_reads_as_its_message() {
    let block = "  splunk:\n    status: PRODUCTION\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        SPLUNK_SETUP,
        &[("gone.yaml", rule("Gone search", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let refused = DeployError::rule(
        DeployFailure::new("tenant_refused", "Splunk refused the delete (HTTP 400)")
            .with_status(400),
    );
    let (registry, _) = recorder("splunk", vec![Err(refused)]);
    let (sent, _) = deploy(ws.path(), &release("splunk", true), &registry);
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("results")
    };
    assert_eq!(results[0].get("status"), Some(&Json::str("failed")));
    assert_eq!(
        results[0].get("error"),
        Some(&Json::str("Splunk refused the delete (HTTP 400)"))
    );
}

#[test]
fn a_deleted_elastic_rule_is_retired_by_its_uuid() {
    let block = "  elastic:\n    status: PRODUCTION\n    query: process.name:cmd.exe\n";
    let ws = workspace(
        "elastic",
        ELASTIC_SETUP,
        &[("gone.yaml", rule("Gone elastic", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder("elastic", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("elastic", true), &registry);
    assert_eq!(
        *recorder.seen.lock().unwrap(),
        [Seen {
            rule_id: GONE.into(),
            operation: Operation::Delete,
            body: String::new(),
        }]
    );
    assert_eq!(rows(&sent)[0].2.as_deref(), Some("delete"));
}

/// Microsoft Defender keeps no deployment state: a deleted rule is retired
/// by its Defender rule id, `opentide-<uuid>` (#1886: Graph refuses an id
/// that begins with a digit, as this uuid does).
#[test]
fn a_deleted_microsoft_defender_rule_is_retired_by_its_rule_id() {
    let block = "  microsoft_defender:\n    status: PRODUCTION\n    query: DeviceEvents\n    \
                 schedule:\n      frequency: 1H\n";
    let ws = workspace(
        "microsoft_defender",
        DEFENDER_SETUP,
        &[("gone.yaml", rule("Gone defender", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder("microsoft_defender", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("microsoft_defender", true), &registry);
    assert_eq!(
        *recorder.seen.lock().unwrap(),
        [Seen {
            rule_id: format!("opentide-{GONE}"),
            operation: Operation::Delete,
            body: String::new(),
        }]
    );
    assert_eq!(rows(&sent)[0].2.as_deref(), Some("delete"));
}

#[test]
fn carbon_black_says_it_cannot_retire_a_deleted_rule() {
    let block = "  carbon_black_cloud:\n    status: PRODUCTION\n    query: process_name:cmd.exe\n";
    let ws = workspace(
        "carbon_black_cloud",
        CBC_SETUP,
        &[("gone.yaml", rule("Gone report", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder("carbon_black_cloud", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("carbon_black_cloud", true), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("results")
    };
    assert_eq!(results[0].get("status"), Some(&Json::str("skipped")));
    assert_eq!(
        results[0].get("reason"),
        Some(&Json::str(
            opentide_cli::commands::deploy_retire::CARBON_BLACK_UNSUPPORTED
        ))
    );
}

/// A SentinelOne workspace that holds `KEPT` and records both rules on
/// SentinelOne. `KEPT`'s status deploys nowhere, so the run sends SentinelOne
/// nothing of its own: what it sends is retirement.
fn s1_state() -> tempfile::TempDir {
    let block = "  sentinel_one:\n    status: DESIGN\n";
    let ws = workspace(
        "sentinel_one",
        S1_SETUP,
        &[("kept.yaml", rule("Kept rule", KEPT, block))],
    );
    record(ws.path(), "sentinel_one", GONE, "42");
    record(ws.path(), "sentinel_one", KEPT, "43");
    ws
}

#[test]
fn an_all_run_retires_what_deployment_state_records_and_forgets_it() {
    let ws = s1_state();
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, _) = deploy(ws.path(), &args, &registry);
    // The orphan is deleted by its recorded id; the kept rule, whose file
    // is there, is never retired.
    assert_eq!(
        *recorder.seen.lock().unwrap(),
        [Seen {
            rule_id: "42".into(),
            operation: Operation::Delete,
            body: String::new(),
        }]
    );
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{GONE}.json"))
            .exists()
    );
    assert!(
        ws.path()
            .join(format!(".opentide/states/deployment/{KEPT}.json"))
            .exists()
    );
    let retired: Vec<_> = rows(&sent).into_iter().filter(|row| row.3).collect();
    assert_eq!(
        retired,
        [(
            GONE.to_owned(),
            "deployed".to_owned(),
            Some("delete".to_owned()),
            true
        )]
    );
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// On Microsoft Defender, whose delete takes any `404` for the rule's, a
/// retirement that fails with `404` is gone already: `skipped`, naming the
/// rule id asked for, as a rule 1.0.0 deployed under the bare uuid may
/// still run.
#[test]
fn a_retirement_the_tenant_no_longer_has_is_skipped_and_forgotten() {
    let block = "  microsoft_defender:\n    status: PRODUCTION\n    query: DeviceEvents\n    \
                 schedule:\n      frequency: 1H\n";
    let ws = workspace(
        "microsoft_defender",
        DEFENDER_SETUP,
        &[("gone.yaml", rule("Gone defender", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let gone =
        DeployError::rule(DeployFailure::new("tenant_refused", "no such rule").with_status(404));
    let (registry, _) = recorder("microsoft_defender", vec![Err(gone)]);
    let (sent, _) = deploy(ws.path(), &release("microsoft_defender", true), &registry);
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("results")
    };
    assert_eq!(results[0].get("status"), Some(&Json::str("skipped")));
    assert_eq!(
        results[0].get("reason"),
        Some(&Json::str(format!("no rule opentide-{GONE} on the tenant")))
    );
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// On Microsoft Defender, a retirement that fails with a `404` that is the
/// route's (the connector's `microsoft_defender_route_not_found`, whose answer does not
/// name the rule) is not gone: it fails, and the binding is kept (#4435).
#[test]
fn a_defender_retirement_a_route_answers_404_fails() {
    let block = "  microsoft_defender:\n    status: PRODUCTION\n    query: DeviceEvents\n    \
                 schedule:\n      frequency: 1H\n";
    let ws = workspace(
        "microsoft_defender",
        DEFENDER_SETUP,
        &[("gone.yaml", rule("Gone defender", GONE, block))],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let route = DeployError::rule(
        DeployFailure::new(
            opentide_connectors::microsoft_defender::ROUTE_NOT_FOUND,
            "route",
        )
        .with_status(404),
    );
    let (registry, _) = recorder("microsoft_defender", vec![Err(route)]);
    let (sent, _) = deploy(ws.path(), &release("microsoft_defender", true), &registry);
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("results")
    };
    assert_eq!(results[0].get("status"), Some(&Json::str("failed")));
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// SentinelOne's delete reads the rule back after a `404` and reports a rule
/// the read confirms gone itself (`RULE_GONE`, above), so a retirement that
/// still fails with `404` met the route's: it fails, and the recorded id is
/// kept (#3849).
#[test]
fn a_sentinel_one_retirement_failed_404_fails_and_keeps_its_id() {
    let ws = s1_state();
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{KEPT}.json")),
    )
    .unwrap();
    let route =
        DeployError::rule(DeployFailure::new("tenant_refused", "no such rule").with_status(404));
    let (registry, _) = recorder("sentinel_one", vec![Err(route)]);
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, _) = deploy(ws.path(), &args, &registry);
    assert_eq!(
        rows(&sent),
        [(
            GONE.to_owned(),
            "failed".to_owned(),
            Some("delete".to_owned()),
            true
        )]
    );
    assert!(
        ws.path()
            .join(format!(".opentide/states/deployment/{GONE}.json"))
            .exists()
    );
    assert_ne!(sent.result.exit, ExitCode::Success);
}

#[test]
fn an_all_run_of_a_workspace_with_no_rule_retires_nothing() {
    let ws = s1_state();
    std::fs::remove_file(ws.path().join("objects/rules/kept.yaml")).unwrap();
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, _) = deploy(ws.path(), &args, &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    assert!(
        warnings(&sent).iter().any(|warning| warning
            .starts_with("the workspace holds no rule, so the 2 deployment state shards")
            && warning.contains("deploy it with a DELETION status and delete its file after")
            && warning.contains("keep one other rule file")),
        "{:?}",
        warnings(&sent)
    );
    assert!(
        ws.path()
            .join(format!(".opentide/states/deployment/{GONE}.json"))
            .exists()
    );
}

#[test]
fn a_change_detection_run_retires_a_deleted_rule_by_its_recorded_id() {
    let ws = s1_state();
    std::fs::write(
        ws.path().join("objects/rules/gone.yaml"),
        rule(
            "Gone rule",
            GONE,
            "  sentinel_one:\n    status: PRODUCTION\n",
        ),
    )
    .unwrap();
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel_one", true), &registry);
    assert_eq!(
        *recorder.seen.lock().unwrap(),
        [Seen {
            rule_id: "42".into(),
            operation: Operation::Delete,
            body: String::new(),
        }]
    );
    assert_eq!(rows(&sent)[0].0, GONE);
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{GONE}.json"))
            .exists()
    );
}

/// A HarfangLab tenant listing `files`, that deletes any YARA file asked for.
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

/// A workspace whose last commit deleted a YARA rule, on the stand-in tenant *server* with the
/// setup's *source* line.
fn retired_yara(server: &wiremock::MockServer, source: &str) -> tempfile::TempDir {
    let ws = workspace(
        "harfanglab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n{source}\n",
            server.uri()
        ),
        &[(
            "gone.yaml",
            rule(
                "Gone YARA",
                GONE,
                "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        context: \
                 [file]\n        os: Windows\n      strings: '$a = \"loader\"'\n      \
                 condition: $a\n",
            ),
        )],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    ws
}

/// What the stand-in received, as `METHOD path`.
fn received(rt: &tokio::runtime::Runtime, server: &wiremock::MockServer) -> Vec<String> {
    rt.block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

const YARA_FILES: &str = "/api/data/threat_intelligence/YaraFile/";

fn marked_file(id: &str) -> serde_json::Value {
    serde_json::json!({
        "id": id,
        "source_id": "yara-src",
        "content": format!("rule r {{ meta: id = \"{GONE}\" condition: true }}"),
    })
}

#[test]
fn a_retired_yara_file_is_deleted_by_its_recorded_id() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[]);
    let ws = retired_yara(&server, "yara_source_id = \"yara-src\"");
    record(ws.path(), "harfanglab", GONE, "41");
    let (sent, text) = deploy(
        ws.path(),
        &release("harfanglab", true),
        &opentide_connectors::builtin(),
    );
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    assert_eq!(
        received(&rt, &server),
        [
            format!("DELETE {YARA_FILES}41/"),
            // Whether a change of kind left a Sigma rule (#4894).
            format!("GET /api/data/threat_intelligence/SigmaRule/{GONE}/"),
        ]
    );
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{GONE}.json"))
            .exists()
    );
}

#[test]
fn a_retired_yara_file_with_no_id_is_found_by_its_marker() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[marked_file("42")]);
    let ws = retired_yara(&server, "yara_source_id = \"yara-src\"");
    let (sent, text) = deploy(
        ws.path(),
        &release("harfanglab", true),
        &opentide_connectors::builtin(),
    );
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    assert_eq!(
        received(&rt, &server),
        [
            format!("GET {YARA_FILES}"),
            format!("DELETE {YARA_FILES}42/"),
            format!("GET /api/data/threat_intelligence/SigmaRule/{GONE}/"),
        ]
    );
}

/// A file no marker finds is never "already gone".
#[test]
fn a_retired_yara_file_no_marker_finds_is_skipped_for_removal_by_hand() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[]);
    let ws = retired_yara(&server, "yara_source_id = \"yara-src\"");
    let (sent, text) = deploy(
        ws.path(),
        &release("harfanglab", true),
        &opentide_connectors::builtin(),
    );
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    assert_eq!(rows(&sent)[0].1, "skipped", "{text}");
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("no results")
    };
    let said = format!("{:?}", results[0]);
    assert!(said.contains("removed by hand"), "{said}");
    assert_eq!(
        received(&rt, &server),
        [
            format!("GET {YARA_FILES}"),
            format!("GET /api/data/threat_intelligence/SigmaRule/{GONE}/"),
        ]
    );
}

#[test]
fn a_retirement_on_a_tenant_with_no_yara_source_sends_no_delete() {
    for bound in [true, false] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = harfanglab_tenant(&rt, &[marked_file("42")]);
        let ws = retired_yara(&server, "sigma_source_id = \"sigma-src\"");
        if bound {
            record(ws.path(), "harfanglab", GONE, "41");
        }
        let (sent, text) = deploy(
            ws.path(),
            &release("harfanglab", true),
            &opentide_connectors::builtin(),
        );
        assert_eq!(sent.result.status, Status::Failed, "{text}");
        assert!(text.contains("harfanglab_rule_lookup_failed"), "{text}");
        assert_eq!(
            received(&rt, &server),
            Vec::<String>::new(),
            "bound {bound}"
        );
        assert_eq!(
            ws.path()
                .join(format!(".opentide/states/deployment/{GONE}.json"))
                .exists(),
            bound,
            "the binding is kept"
        );
    }
}

/// A rule deployed as YARA, then changed to `sigma`, keeps the file's binding: retiring it
/// deletes both, the file by its id and the Sigma rule by its uuid.
#[test]
fn a_retired_sigma_rule_with_a_yara_binding_deletes_both() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[]);
    let ws = workspace(
        "harfanglab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nyara_source_id = \
             \"yara-src\"\nsigma_source_id = \"sigma-src\"\n",
            server.uri()
        ),
        &[(
            "gone.yaml",
            rule(
                "Gone Sigma",
                GONE,
                "  harfanglab:\n    status: STAGING\n    sigma:\n      logsource:\n        \
                 category: process_creation\n        product: windows\n      selections:\n        \
                 - name: selection\n          field: Image\n          value: cmd.exe\n      \
                 condition: selection\n",
            ),
        )],
    );
    deleted_in_last_commit(ws.path(), "gone.yaml");
    record(ws.path(), "harfanglab", GONE, "41");
    let (sent, text) = deploy(
        ws.path(),
        &release("harfanglab", true),
        &opentide_connectors::builtin(),
    );
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    let mut got = received(&rt, &server);
    got.sort();
    assert_eq!(
        got,
        [
            format!("DELETE /api/data/threat_intelligence/SigmaRule/{GONE}/"),
            format!("DELETE {YARA_FILES}41/"),
            format!("GET /api/data/threat_intelligence/SigmaRule/{GONE}/"),
        ]
    );
}

/// Adds the tenant `other` to *platform*, with *setup* and the *extra* lines.
fn other_tenant(ws: &Path, platform: &str, setup: &str, extra: &str) {
    let config = ws.join(format!(
        ".opentide/configurations/platforms/{platform}.toml"
    ));
    let text = std::fs::read_to_string(&config).unwrap();
    let other = format!(
        "\n[[tenants]]\nname = \"other\"\nstrategies = [\"RELEASE\"]\n{extra}[tenants.setup]\n{setup}"
    );
    std::fs::write(&config, text + &other).unwrap();
}

/// Commits what `ws` holds.
fn committed(ws: &Path) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "change"]);
}

/// Each planned change: `tenant action`, ` (deselected)` after a retirement
/// of a rule whose file is still there.
fn planned(sent: &Sent) -> Vec<String> {
    let Some(Json::Array(changes)) = get(sent, "changes") else {
        return Vec::new();
    };
    let text =
        |change: &Json, key: &str| change.get(key).and_then(Json::as_str).unwrap().to_owned();
    changes
        .iter()
        .map(|change| {
            let deselected = change.get("deselected") == Some(&Json::Bool(true));
            assert!(!deselected || change.get("retired") == Some(&Json::Bool(true)));
            format!(
                "{} {}{}",
                text(change, "tenant"),
                text(change, "action"),
                if deselected { " (deselected)" } else { "" }
            )
        })
        .collect()
}

const OTHER_ELASTIC: &str = "url = \"https://other.invalid\"\napi_key = \"$ELASTIC_API_KEY\"\n";

/// An Elastic block of *status*, with the *tenants* line's value.
fn elastic_block(status: &str, tenants: &str) -> String {
    let tenants = match tenants {
        "" => String::new(),
        listed => format!("    tenants: {listed}\n"),
    };
    format!("  elastic:\n    status: {status}\n    query: process.name:cmd.exe\n{tenants}")
}

/// A push that changes the Elastic rule's configurations from *before* to
/// *after*, on the tenants `lab` and `other` (*setup*, *extra* lines).
fn edited(
    (setup, extra): (&str, &str),
    before: &str,
    after: &str,
    prune: bool,
) -> (Vec<String>, Vec<String>) {
    let file = |block: &str| rule("Edited rule", GONE, block);
    let ws = workspace("elastic", ELASTIC_SETUP, &[("rule.yaml", file(before))]);
    other_tenant(ws.path(), "elastic", setup, extra);
    committed(ws.path());
    std::fs::write(ws.path().join("objects/rules/rule.yaml"), file(after)).unwrap();
    committed(ws.path());
    let (registry, _) = recorder("elastic", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("elastic", prune), &registry);
    (planned(&sent), warnings(&sent))
}

/// #4719: a rule whose file no longer selects a tenant is retired there, and
/// only there: its platform block removed, or the tenant dropped from it.
#[test]
fn a_rule_is_retired_from_the_tenants_its_file_no_longer_selects() {
    let both = elastic_block("PRODUCTION", "");
    let named = elastic_block("PRODUCTION", "[lab, other]");
    let lab = elastic_block("PRODUCTION", "[lab]");
    let elsewhere = sentinel_block("PRODUCTION");
    let other = (OTHER_ELASTIC, "");
    let manual = (OTHER_ELASTIC, "manual = true\n");
    let only_other = elastic_block("PRODUCTION", "[other]");
    let gone = "other delete (deselected)";
    for (case, tenant, before, after, expected) in [
        (
            "the block removed",
            other,
            &both,
            elsewhere,
            &["lab delete (deselected)", gone][..],
        ),
        (
            "a tenant dropped",
            other,
            &named,
            lab.clone(),
            &["lab upsert", gone],
        ),
        (
            "a list added",
            other,
            &both,
            lab.clone(),
            &["lab upsert", gone],
        ),
        (
            "the list of a manual tenant removed",
            manual,
            &named,
            both.clone(),
            &["lab upsert", gone],
        ),
        // The rule named it, so its removal from the list is the rule's.
        (
            "the only list of a manual tenant removed",
            manual,
            &only_other,
            both.clone(),
            &["lab upsert", gone],
        ),
        // The configuration made it manual: the rule never named it.
        (
            "nothing dropped",
            manual,
            &both,
            both.replace("cmd.exe", "x.exe"),
            &["lab upsert"],
        ),
        (
            "every tenant still selected",
            other,
            &named,
            both.clone(),
            &["lab upsert", "other upsert"],
        ),
        // A status that deploys nowhere is not a removal.
        (
            "only the status changed",
            other,
            &both,
            elastic_block("DESIGN", ""),
            &[],
        ),
        (
            "the status changed and a tenant dropped",
            other,
            &both,
            elastic_block("DESIGN", "[lab]"),
            &[gone],
        ),
    ] {
        let (changes, warned) = edited(tenant, before, &after, true);
        assert_eq!(changes, expected, "{case}: {warned:?}");
    }
}

/// Two files hold one UUID: each selects its tenants, so an edit of either
/// retires nothing; the tenant neither selects is.
#[test]
fn each_file_that_holds_the_rule_speaks_for_its_tenants() {
    let file = |tenants: &str, query: &str| {
        let block = elastic_block("PRODUCTION", tenants).replace("cmd.exe", query);
        rule("Edited rule", GONE, &block)
    };
    for (after, expected) in [
        ("[lab]", &[][..]),
        ("[other]", &["lab delete (deselected)"]),
    ] {
        let files = [
            ("a.yaml", file("[lab]", "a.exe")),
            ("b.yaml", file("[other]", "b.exe")),
        ];
        let ws = workspace("elastic", ELASTIC_SETUP, &files);
        other_tenant(ws.path(), "elastic", OTHER_ELASTIC, "");
        committed(ws.path());
        std::fs::write(ws.path().join("objects/rules/a.yaml"), file(after, "c.exe")).unwrap();
        committed(ws.path());
        let (registry, _) = recorder("elastic", Vec::new());
        let (sent, _) = deploy(ws.path(), &release("elastic", true), &registry);
        let mut deletes = planned(&sent);
        deletes.retain(|change| change.contains("delete"));
        assert_eq!(deletes, expected, "{after}: {:?}", warnings(&sent));
    }
}

/// A file whose `configurations` are gone does not say the rule left its
/// platforms; an empty mapping does.
#[test]
fn a_file_without_configurations_drops_no_tenant() {
    let other = (OTHER_ELASTIC, "");
    let both = elastic_block("PRODUCTION", "");
    let (changes, _) = edited(other, &both, "", true);
    assert_eq!(changes, [""; 0]);
    let empty = |text: String| text.replace("configurations:\n", "configurations: {}\n");
    let ws = workspace(
        "elastic",
        ELASTIC_SETUP,
        &[("rule.yaml", rule("R", GONE, &both))],
    );
    committed(ws.path());
    let path = ws.path().join("objects/rules/rule.yaml");
    std::fs::write(path, empty(rule("R", GONE, ""))).unwrap();
    committed(ws.path());
    let (registry, _) = recorder("elastic", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("elastic", true), &registry);
    assert_eq!(planned(&sent), ["lab delete (deselected)"]);
    let Some(Json::Array(results)) = get(&sent, "results") else {
        panic!("results")
    };
    assert_eq!(results[0].get("deselected"), Some(&Json::Bool(true)));
}

/// A tenant deployment state records that the configuration no longer has is
/// named, for a rule whose file dropped it as for one whose file is gone.
#[test]
fn a_dropped_tenant_that_is_no_longer_configured_is_warned_about() {
    for (block, said) in [
        ("  sentinel:\n    status: DESIGN\n", true),
        ("  sentinel_one:\n    status: DESIGN\n", false),
    ] {
        let files = [("kept.yaml", rule("Kept rule", KEPT, block))];
        let ws = workspace("sentinel_one", S1_SETUP, &files);
        record(ws.path(), "sentinel_one", KEPT, "43");
        let shard = ws
            .path()
            .join(format!(".opentide/states/deployment/{KEPT}.json"));
        let text = std::fs::read_to_string(&shard).unwrap();
        std::fs::write(&shard, text.replace("\"lab\"", "\"old\"")).unwrap();
        let (registry, recorder) = recorder("sentinel_one", Vec::new());
        let mut args = release("sentinel_one", true);
        args.all = true;
        let (sent, _) = deploy(ws.path(), &args, &registry);
        assert!(recorder.seen.lock().unwrap().is_empty());
        let start =
            format!("rule {KEPT} no longer selects the tenant and deployment state records");
        let warned = warnings(&sent);
        assert_eq!(
            warned.iter().any(|w| w.starts_with(&start)),
            said,
            "{warned:?}"
        );
    }
}

/// Without `--prune` nothing is retired, and the warning says what the file
/// dropped, not that it is gone.
#[test]
fn without_prune_a_dropped_tenant_is_only_warned_about() {
    let (changes, warned) = edited(
        (OTHER_ELASTIC, ""),
        &elastic_block("PRODUCTION", ""),
        &elastic_block("PRODUCTION", "[lab]"),
        false,
    );
    assert_eq!(changes, ["lab upsert"]);
    let said = format!(
        "1 rule deployed earlier no longer selects its tenant and is not retired from 1 tenant: \
         Edited rule ({GONE}); a --strategy RELEASE run with --prune retires it"
    );
    assert!(warned.contains(&said), "{warned:?}");
}

/// A delete on a dropped tenant would reach the rule on the tenant of the
/// same backend the file still selects: it is never sent, and the run says so
/// when it cannot tell whether the backends are one.
#[test]
fn a_dropped_tenant_that_shares_its_backend_with_a_selected_one_is_left() {
    let unknown = "url = \"$OTHER_URL\"\napi_key = \"$ELASTIC_API_KEY\"\n";
    for (setup, warns) in [(ELASTIC_SETUP, false), (unknown, true)] {
        let (changes, warned) = edited(
            (setup, ""),
            &elastic_block("PRODUCTION", ""),
            &elastic_block("DESIGN", "[lab]"),
            true,
        );
        assert_eq!(changes, [""; 0], "{setup}");
        let said = (warned.iter()).any(|warning| warning.contains("which may reach the same"));
        assert_eq!(said, warns, "{setup}: {warned:?}");
    }
}

/// A file moved in the push that dropped a tenant is compared with the one
/// that holds the rule now; one whose UUID changed no longer holds the rule.
#[test]
fn a_changed_file_is_compared_by_the_rule_it_holds() {
    let both = elastic_block("DESIGN", "").replace("DESIGN", "PRODUCTION");
    let lab = elastic_block("PRODUCTION", "[lab]");
    for (case, file, uuid, expected) in [
        (
            "moved",
            "new.yaml",
            GONE,
            &["lab upsert", "other delete (deselected)"][..],
        ),
        (
            "another UUID",
            "rule.yaml",
            KEPT,
            &["lab upsert", "lab delete", "other delete"],
        ),
        // Not a UUID: the run cannot tell which rule the file holds.
        ("no UUID", "rule.yaml", "00000000-typo", &["lab upsert"]),
    ] {
        let ws = workspace(
            "elastic",
            ELASTIC_SETUP,
            &[("rule.yaml", rule("Edited rule", GONE, &both))],
        );
        other_tenant(ws.path(), "elastic", OTHER_ELASTIC, "");
        committed(ws.path());
        std::fs::remove_file(ws.path().join("objects/rules/rule.yaml")).unwrap();
        std::fs::write(
            ws.path().join("objects/rules").join(file),
            rule("Edited rule", uuid, &lab),
        )
        .unwrap();
        committed(ws.path());
        let (registry, recorder) = recorder("elastic", Vec::new());
        let (sent, _) = deploy(ws.path(), &release("elastic", true), &registry);
        let retired = |change: &&String| change.contains("delete");
        let got = planned(&sent);
        assert_eq!(
            got.iter().filter(retired).collect::<Vec<_>>(),
            expected
                .iter()
                .filter(|change| change.contains("delete"))
                .collect::<Vec<_>>(),
            "{case}: {:?}",
            warnings(&sent)
        );
        let seen = recorder.seen.lock().unwrap();
        let deletes = seen
            .iter()
            .filter(|seen| seen.operation == Operation::Delete);
        assert!(deletes.clone().all(|seen| seen.rule_id == GONE), "{case}");
    }
}

/// A rule file that does not load may hold the block the rule seems to have
/// lost: nothing is retired, and the run says why.
#[test]
fn an_unreadable_rule_file_keeps_the_tenants_another_dropped() {
    let block = elastic_block("PRODUCTION", "");
    let files = [("rule.yaml", rule("Edited rule", GONE, &block))];
    let ws = workspace("elastic", ELASTIC_SETUP, &files);
    committed(ws.path());
    let moved = rule("Edited rule", GONE, &sentinel_block("PRODUCTION"));
    std::fs::write(ws.path().join("objects/rules/rule.yaml"), moved).unwrap();
    committed(ws.path());
    std::fs::write(ws.path().join("objects/rules/broken.yaml"), "name: [\n").unwrap();
    let (registry, recorder) = recorder("elastic", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("elastic", true), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    let warned = warnings(&sent);
    assert!(
        warned.iter().any(|warning| warning.starts_with(
            "1 rule no longer selects a tenant deployed to earlier, but 1 object file could not"
        )),
        "{warned:?}"
    );
}

/// On a platform whose ids deployment state records, an `--all` run retires
/// the tenants it records that the rule's file no longer selects, and forgets
/// them; the tenant it still selects keeps its id.
#[test]
fn an_all_run_retires_the_recorded_tenants_a_rule_no_longer_selects() {
    let other = S1_SETUP.replace("s1.invalid", "s1-other.invalid");
    for (block, left) in [
        (
            "  sentinel_one:\n    status: DESIGN\n    tenants: [lab]\n",
            true,
        ),
        ("  sentinel:\n    status: DESIGN\n", false),
    ] {
        let ws = workspace(
            "sentinel_one",
            S1_SETUP,
            &[("kept.yaml", rule("Kept rule", KEPT, block))],
        );
        other_tenant(ws.path(), "sentinel_one", &other, "");
        record(ws.path(), "sentinel_one", KEPT, "43");
        let shard = ws
            .path()
            .join(format!(".opentide/states/deployment/{KEPT}.json"));
        let text = std::fs::read_to_string(&shard).unwrap();
        std::fs::write(&shard, text.replace("\"43\"", "\"43\", \"other\": \"44\"")).unwrap();
        let (registry, recorder) = recorder("sentinel_one", Vec::new());
        let mut args = release("sentinel_one", true);
        args.all = true;
        let (sent, _) = deploy(ws.path(), &args, &registry);
        let seen = recorder.seen.lock().unwrap();
        let mut ids: Vec<&str> = seen.iter().map(|seen| seen.rule_id.as_str()).collect();
        ids.sort_unstable();
        assert!(seen.iter().all(|seen| seen.operation == Operation::Delete));
        assert_eq!(
            ids,
            if left { vec!["44"] } else { vec!["43", "44"] },
            "{:?}",
            warnings(&sent)
        );
        let now = std::fs::read_to_string(&shard).unwrap_or_default();
        assert_eq!(now.contains("\"43\""), left, "{now}");
        assert!(!now.contains("\"44\""), "{now}");
    }
}

/// One run that updates the rule on a tenant and retires it on another keeps
/// the first's id and forgets the second's, whichever it writes last.
#[test]
fn a_run_that_updates_and_retires_one_rule_records_both() {
    let block = |tenants: &str| {
        format!(
            "  sentinel_one:\n    status: PRODUCTION\n    tenants: {tenants}\n    condition:\n      \
             type: Events\n      query: EventType = \"Process Creation\"\n"
        )
    };
    let file = |tenants: &str| rule("Kept rule", KEPT, &block(tenants));
    let files = [("kept.yaml", file("[lab, other]"))];
    let ws = workspace("sentinel_one", S1_SETUP, &files);
    let other = S1_SETUP.replace("s1.invalid", "s1-other.invalid");
    other_tenant(ws.path(), "sentinel_one", &other, "");
    record(ws.path(), "sentinel_one", KEPT, "77");
    let shard = ws
        .path()
        .join(format!(".opentide/states/deployment/{KEPT}.json"));
    let text = std::fs::read_to_string(&shard).unwrap();
    std::fs::write(&shard, text.replace("\"77\"", "\"77\", \"other\": \"44\"")).unwrap();
    committed(ws.path());
    std::fs::write(ws.path().join("objects/rules/kept.yaml"), file("[lab]")).unwrap();
    committed(ws.path());
    let (registry, _) = recorder("sentinel_one", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel_one", true), &registry);
    assert_eq!(
        planned(&sent),
        ["lab update", "other delete (deselected)"],
        "{:?}",
        sent.result
    );
    let now = std::fs::read_to_string(&shard).unwrap();
    assert!(now.contains("\"77\"") && !now.contains("\"44\""), "{now}");
}

/// The delete of a `REMOVED` rule is sent again when its file goes, in case it
/// failed: only with `--prune`, with no warning without, and however many such
/// files a push cleans up.
#[test]
fn the_delete_of_a_removed_rule_is_sent_again_when_its_file_goes() {
    let harfanglab = "url = \"hl.invalid\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
                      yara_source_id = \"y\"\nsigma_source_id = \"s\"\n";
    let sigma = "  harfanglab:\n    status: REMOVED\n    sigma:\n      condition: selection\n";
    for (platform, setup, block, prune) in [
        ("elastic", ELASTIC_SETUP, elastic_block("REMOVED", ""), true),
        (
            "elastic",
            ELASTIC_SETUP,
            elastic_block("REMOVED", ""),
            false,
        ),
        ("harfanglab", harfanglab, sigma.to_owned(), true),
    ] {
        let uuid = |n: usize| format!("00000000-0000-4000-8113-0000000001{n:02}");
        let names: Vec<String> = (0..3).map(|n| format!("r{n}.yaml")).collect();
        let files: Vec<(&str, String)> = (names.iter().enumerate())
            .map(|(n, name)| (name.as_str(), rule(&format!("Rule {n}"), &uuid(n), &block)))
            .collect();
        let ws = workspace(platform, setup, &files);
        std::fs::write(
            ws.path().join(".opentide/configurations/deployment.toml"),
            "[deployment]\nmax_changed_rules = 1\n",
        )
        .unwrap();
        committed(ws.path());
        for name in &names {
            std::fs::remove_file(ws.path().join("objects/rules").join(name)).unwrap();
        }
        committed(ws.path());
        let (registry, recorder) = recording(platform, Vec::new(), true);
        let (sent, _) = deploy(ws.path(), &release(platform, prune), &registry);
        let seen = recorder.seen.lock().unwrap().len();
        assert_eq!(seen, if prune { 3 } else { 0 }, "{:?}", sent.result);
        assert!(rows(&sent).iter().all(|row| row.1 == "skipped"));
        assert!(get(&sent, "retirable").is_none());
        assert_eq!(sent.result.exit, ExitCode::Success);
        let warned = warnings(&sent);
        assert!(
            !warned.iter().any(|w| w.contains("not retired")),
            "{warned:?}"
        );
    }
}

/// A tenant that fails before it takes the first retirement could not be
/// used: the rule is not reported as one the tenant refused.
#[test]
fn a_tenant_that_fails_before_any_retirement_is_reported_as_unusable() {
    let ws = sentinel_push();
    let refused = DeployError::tenant(DeployFailure::new("acme_key_refused", "the key is refused"));
    let (registry, _) = recorder("sentinel", vec![Err(refused)]);
    let (sent, stderr) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert_eq!(
        rows(&sent),
        [(
            GONE.to_owned(),
            "not_attempted".to_owned(),
            Some("delete".to_owned()),
            false
        )],
        "{stderr}"
    );
    assert_eq!(
        sent.result.message.as_deref(),
        Some("Deployment to sentinel failed on tenant lab: acme_key_refused: the key is refused")
    );
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// How a [`Scripted`] deployer answers a request.
type Reply = dyn Fn(&DeployRequest) -> Result<DeployOutcome, DeployError> + Send + Sync;

/// What a [`Scripted`] deployer was sent: the rule id, the operation, and why
/// the ids other rules bind were not known.
type Asked = Arc<Mutex<Vec<(String, Operation, Option<String>)>>>;

/// A deployer of the platform `id` that answers each request with `reply`.
struct Scripted {
    id: &'static str,
    reply: Box<Reply>,
    asked: Asked,
}

impl Platform for Scripted {
    fn id(&self) -> &'static str {
        self.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

impl Deployer for Scripted {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.asked.lock().unwrap().push((
            request.rule_id.clone(),
            request.operation,
            request.bound_unknown.clone(),
        ));
        let answer = (self.reply)(request);
        Box::pin(async move { answer })
    }
}

/// A [`Scripted`] `platform` deployer, registered, and what it is sent.
fn scripted(
    platform: &'static str,
    reply: impl Fn(&DeployRequest) -> Result<DeployOutcome, DeployError> + Send + Sync + 'static,
) -> (Registry, Asked) {
    let asked = Asked::default();
    let mut registry = Registry::new();
    registry
        .register(Box::new(Scripted {
            id: platform,
            reply: Box::new(reply),
            asked: Arc::clone(&asked),
        }))
        .unwrap();
    (registry, asked)
}

/// The tenant's answer that it did what *request* asked.
fn done(request: &DeployRequest) -> DeployOutcome {
    let remote = (request.operation != Operation::Delete).then(|| "77".to_owned());
    DeployOutcome::new(remote, request.operation)
}

/// The rule ids asked, with their operations.
fn sent_ids(asked: &Asked) -> Vec<(String, Operation)> {
    let asked = asked.lock().unwrap();
    asked.iter().map(|seen| (seen.0.clone(), seen.1)).collect()
}

/// Leaves the tenant `lab` of *platform* taking PREVIEW runs only, so a pull
/// request deletes through its binding.
fn preview_only(ws: &Path, platform: &str) {
    let config = ws.join(format!(
        ".opentide/configurations/platforms/{platform}.toml"
    ));
    let text = std::fs::read_to_string(&config).unwrap();
    let preview = text.replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]");
    assert_ne!(preview, text);
    std::fs::write(&config, preview).unwrap();
}

/// The result row of the rule *uuid* on *tenant*: `(status, reason)`.
fn outcome_of(sent: &Sent, tenant: &str, uuid: &str) -> (String, Option<String>) {
    let row = row_of(sent, tenant, uuid);
    let text = |key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
    (
        text("status").unwrap(),
        text("reason").or_else(|| text("error")),
    )
}

fn row_of<'a>(sent: &'a Sent, tenant: &str, uuid: &str) -> &'a Json {
    let Some(Json::Array(results)) = get(sent, "results") else {
        panic!("no results in {:?}", sent.result)
    };
    results
        .iter()
        .find(|row| {
            row.get("id").and_then(Json::as_str) == Some(uuid)
                && row.get("tenant").and_then(Json::as_str) == Some(tenant)
        })
        .unwrap_or_else(|| panic!("no row of {uuid} on {tenant}: {results:?}"))
}

/// Removes the object git holds for *spec* (`HEAD~1:path`) from `ws`, as a
/// partial clone lacks it.
fn lose_object(ws: &Path, spec: &str) {
    let output = isolate::command(&mut std::process::Command::new("git"))
        .args(["rev-parse", spec])
        .current_dir(ws)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let id = String::from_utf8(output.stdout).unwrap();
    let (folder, file) = id.trim().split_at(2);
    std::fs::remove_file(ws.join(".git/objects").join(folder).join(file)).unwrap();
}

/// A diff whose old version of a file does not read does not say which rules
/// were deleted: nothing is retired, the rule whose file the same diff does
/// show deleted included, and the run says why.
#[test]
fn a_diff_whose_old_files_do_not_read_retires_nothing() {
    let ws = sentinel_push();
    git(ws.path(), &["reset", "-q", "--hard", "HEAD~1"]);
    std::fs::create_dir_all(ws.path().join("objects/rules/team")).unwrap();
    std::fs::write(ws.path().join("objects/rules/team/notes.yaml"), "a: 1\n").unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "notes"]);
    git(
        ws.path(),
        &[
            "rm",
            "-q",
            "objects/rules/gone.yaml",
            "objects/rules/team/notes.yaml",
        ],
    );
    git(ws.path(), &["commit", "-q", "-m", "delete"]);
    // Only the search for deleted rules reads a file of a subfolder.
    lose_object(ws.path(), "HEAD~1:objects/rules/team/notes.yaml");
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    assert!(get(&sent, "retirable").is_none());
    let warned = warnings(&sent);
    assert!(
        warned.iter().any(|warning| warning
            .starts_with("cannot tell which rule files the run deleted, so none is retired: ")),
        "{warned:?}"
    );
}

/// A deleted rule file whose last version names no UUID says which rule is to
/// be removed to nobody: nothing is sent for it, and the run names the file.
/// The other files the run deleted are still retired.
#[test]
fn a_deleted_file_naming_no_uuid_is_named_and_nothing_is_sent_for_it() {
    let block = sentinel_block("PRODUCTION");
    let nameless = rule("Nameless rule", KEPT, &block).replace(&format!("  uuid: {KEPT}\n"), "");
    let files = [
        ("anon.yaml", nameless),
        ("gone.yaml", rule("Gone rule", GONE, &block)),
    ];
    let ws = workspace("sentinel", SENTINEL_SETUP, &files);
    committed(ws.path());
    for (file, _) in &files {
        std::fs::remove_file(ws.path().join("objects/rules").join(file)).unwrap();
    }
    committed(ws.path());
    let (registry, asked) = scripted("sentinel", |request| Ok(done(request)));
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert_eq!(sent_ids(&asked), [(GONE.to_owned(), Operation::Delete)]);
    let said = "objects/rules/anon.yaml was deleted, but its last version names no rule UUID, so \
                its rule cannot be retired: remove it from the tenants by hand";
    let warned = warnings(&sent);
    assert!(warned.iter().any(|warning| warning == said), "{warned:?}");
}

/// Two deleted files that held one UUID are one rule: it is deleted once.
#[test]
fn two_deleted_files_of_one_rule_retire_it_once() {
    let block = sentinel_block("PRODUCTION");
    let files = [
        ("copy.yaml", rule("Gone copy", GONE, &block)),
        ("gone.yaml", rule("Gone rule", GONE, &block)),
    ];
    let ws = workspace("sentinel", SENTINEL_SETUP, &files);
    committed(ws.path());
    for (file, _) in &files {
        std::fs::remove_file(ws.path().join("objects/rules").join(file)).unwrap();
    }
    committed(ws.path());
    let (registry, recorder) = recorder("sentinel", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert_eq!(recorder.seen.lock().unwrap().len(), 1, "{:?}", sent.result);
    assert_eq!(rows(&sent).len(), 1);
}

/// A file deploy does not read that is changed, not deleted, deletes no rule,
/// though it no longer holds the UUID it held.
#[test]
fn a_file_changed_where_deploy_does_not_read_it_is_no_deletion() {
    let block = "  sentinel_one:\n    status: PRODUCTION\n";
    let ws = workspace("sentinel_one", S1_SETUP, &[]);
    let path = ws.path().join("objects/rules/team/gone.yaml");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, rule("Gone rule", GONE, block)).unwrap();
    record(ws.path(), "sentinel_one", GONE, "42");
    committed(ws.path());
    std::fs::write(&path, rule("Other rule", KEPT, block)).unwrap();
    committed(ws.path());
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel_one", true), &registry);
    assert!(
        recorder.seen.lock().unwrap().is_empty(),
        "{:?}",
        sent.result
    );
    let shard = format!(".opentide/states/deployment/{GONE}.json");
    assert!(ws.path().join(shard).exists());
}

/// A copy of a rule in a subfolder, deleted while the rule's file is in the
/// rules folder, says nothing of the rule: that file speaks for it.
#[test]
fn a_copy_deleted_where_deploy_does_not_read_it_speaks_for_nothing() {
    let sentinel = rule("Kept rule", GONE, &sentinel_block("PRODUCTION"));
    let ws = workspace("sentinel_one", S1_SETUP, &[("rule.yaml", sentinel)]);
    let copy = ws.path().join("objects/rules/team/copy.yaml");
    std::fs::create_dir_all(copy.parent().unwrap()).unwrap();
    let block = "  sentinel_one:\n    status: PRODUCTION\n";
    std::fs::write(&copy, rule("Copy", GONE, block)).unwrap();
    record(ws.path(), "sentinel_one", GONE, "42");
    committed(ws.path());
    std::fs::remove_file(&copy).unwrap();
    committed(ws.path());
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("sentinel_one", true), &registry);
    assert!(
        recorder.seen.lock().unwrap().is_empty(),
        "{:?}",
        sent.result
    );
    let shard = format!(".opentide/states/deployment/{GONE}.json");
    assert!(ws.path().join(shard).exists());
}

/// A deleted HarfangLab rule whose block is neither a Sigma nor a YARA rule
/// does not say what to delete: nothing is sent, and its row says why.
#[test]
fn a_deleted_harfanglab_block_of_neither_kind_is_skipped_with_why() {
    let setup = "url = \"hl.invalid\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
                 yara_source_id = \"y\"\nsigma_source_id = \"s\"\n";
    let block = "  harfanglab:\n    status: STAGING\n";
    let file = ("gone.yaml", rule("Gone rule", GONE, block));
    let ws = workspace("harfanglab", setup, &[file]);
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder("harfanglab", Vec::new());
    let (sent, _) = deploy(ws.path(), &release("harfanglab", true), &registry);
    assert!(recorder.seen.lock().unwrap().is_empty());
    assert_eq!(
        outcome_of(&sent, "lab", GONE),
        (
            "skipped".to_owned(),
            Some(
                "the deleted rule's harfanglab block is neither a sigma nor a yara rule".to_owned()
            )
        )
    );
}

/// Two rules whose files dropped a tenant are named in the plural, without
/// `--prune` and beside a file that does not load; neither run sends a delete.
#[test]
fn two_rules_that_dropped_a_tenant_are_named_in_the_plural() {
    let both = elastic_block("PRODUCTION", "");
    let lab = elastic_block("PRODUCTION", "[lab]");
    for (prune, broken, said) in [
        (
            false,
            false,
            "2 rules deployed earlier no longer select their tenant and are not retired from 1 \
             tenant: ",
        ),
        (
            true,
            true,
            "2 rules no longer select a tenant deployed to earlier, but 1 object file could not \
             be read",
        ),
    ] {
        let files = |block: &str| {
            [
                ("a.yaml", rule("A", GONE, block)),
                ("b.yaml", rule("B", KEPT, block)),
            ]
        };
        let ws = workspace("elastic", ELASTIC_SETUP, &files(&both));
        other_tenant(ws.path(), "elastic", OTHER_ELASTIC, "");
        committed(ws.path());
        for (file, text) in files(&lab) {
            std::fs::write(ws.path().join("objects/rules").join(file), text).unwrap();
        }
        committed(ws.path());
        if broken {
            std::fs::write(ws.path().join("objects/rules/broken.yaml"), "name: [\n").unwrap();
        }
        let (registry, recorder) = recorder("elastic", Vec::new());
        let (sent, _) = deploy(ws.path(), &release("elastic", prune), &registry);
        let seen = recorder.seen.lock().unwrap();
        assert!(seen.iter().all(|seen| seen.operation != Operation::Delete));
        let warned = warnings(&sent);
        assert!(
            warned.iter().any(|warning| warning.starts_with(said)),
            "{warned:?}"
        );
    }
}

/// A tenant the configuration made manual, on a rule that never listed it, was
/// not dropped by the rule: its recorded rule is left there.
#[test]
fn a_manual_tenant_the_rule_never_listed_is_not_retired() {
    let block = "  sentinel_one:\n    status: DESIGN\n";
    let file = ("kept.yaml", rule("Kept rule", KEPT, block));
    let ws = workspace("sentinel_one", S1_SETUP, &[file]);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel_one.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let manual = text.replace("name = \"lab\"\n", "name = \"lab\"\nmanual = true\n");
    assert_ne!(manual, text);
    std::fs::write(&config, manual).unwrap();
    record(ws.path(), "sentinel_one", KEPT, "43");
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, _) = deploy(ws.path(), &args, &registry);
    assert!(
        recorder.seen.lock().unwrap().is_empty(),
        "{:?}",
        sent.result
    );
    let shard = format!(".opentide/states/deployment/{KEPT}.json");
    assert!(ws.path().join(shard).exists());
}

/// A workspace whose last commit deleted the Sentinel rules *uuids*, on the
/// tenant `lab`.
fn sentinel_deleted(uuids: &[String]) -> tempfile::TempDir {
    let block = sentinel_block("PRODUCTION");
    let names: Vec<String> = (0..uuids.len()).map(|n| format!("r{n}.yaml")).collect();
    let files: Vec<(&str, String)> = (names.iter().zip(uuids).enumerate())
        .map(|(n, (name, uuid))| (name.as_str(), rule(&format!("Rule {n}"), uuid, &block)))
        .collect();
    let ws = workspace("sentinel", SENTINEL_SETUP, &files);
    committed(ws.path());
    for name in &names {
        std::fs::remove_file(ws.path().join("objects/rules").join(name)).unwrap();
    }
    committed(ws.path());
    ws
}

/// A tenant that fails while a rule is retired, after it took another, is
/// sent no further delete; the other tenant goes on.
#[test]
fn a_tenant_that_fails_a_retirement_is_sent_no_more_and_the_others_go_on() {
    let uuids: Vec<String> = (1..=3)
        .map(|n| format!("00000000-0000-4000-8113-00000000010{n}"))
        .collect();
    let ws = sentinel_deleted(&uuids);
    let other = SENTINEL_SETUP.replace("\"soc\"", "\"other-soc\"");
    other_tenant(ws.path(), "sentinel", &other, "");
    let calls = std::sync::atomic::AtomicUsize::new(0);
    let (registry, asked) = scripted("sentinel", move |request| {
        if calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) == 1 {
            let failure = DeployFailure::new("acme_key_refused", "the key is refused");
            return Err(DeployError::tenant(failure));
        }
        Ok(done(request))
    });
    let (sent, stderr) = deploy(ws.path(), &release("sentinel", true), &registry);
    let asked: Vec<String> = sent_ids(&asked).into_iter().map(|seen| seen.0).collect();
    // `lab`: the first, then the one that fails. `other`: all three.
    let mut expected = uuids[..2].to_vec();
    expected.extend(uuids.clone());
    assert_eq!(asked, expected, "{stderr}");
    assert_eq!(outcome_of(&sent, "lab", &uuids[0]).0, "deployed");
    assert_eq!(outcome_of(&sent, "lab", &uuids[1]).0, "failed");
    assert_eq!(
        outcome_of(&sent, "lab", &uuids[2]),
        (
            "not_attempted".to_owned(),
            Some("not attempted: tenant lab failed".to_owned())
        )
    );
    for uuid in &uuids {
        assert_eq!(outcome_of(&sent, "other", uuid).0, "deployed", "{uuid}");
    }
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// A tenant that failed on the run's own rules is sent no retirement.
#[test]
fn a_tenant_the_rules_stopped_is_sent_no_retirement() {
    let block = sentinel_block("PRODUCTION");
    let ws = sentinel_push();
    git(ws.path(), &["reset", "-q", "--hard", "HEAD~1"]);
    std::fs::remove_file(ws.path().join("objects/rules/gone.yaml")).unwrap();
    std::fs::write(
        ws.path().join("objects/rules/kept.yaml"),
        rule("Kept rule", KEPT, &block.replace("SecurityEvent", "Syslog")),
    )
    .unwrap();
    committed(ws.path());
    let (registry, asked) = scripted("sentinel", |_| {
        let failure = DeployFailure::new("acme_key_refused", "the key is refused");
        Err(DeployError::tenant(failure))
    });
    let (sent, stderr) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert_eq!(
        sent_ids(&asked),
        [(KEPT.to_owned(), Operation::Update)],
        "{stderr}"
    );
    assert_eq!(
        outcome_of(&sent, "lab", GONE).0,
        "not_attempted",
        "{stderr}"
    );
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// A platform the run has no deployer for retires nothing, and each tenant's
/// row fails saying so.
#[test]
fn a_platform_with_no_deployer_fails_each_retirement_unsent() {
    let ws = sentinel_push();
    let other = SENTINEL_SETUP.replace("\"soc\"", "\"other-soc\"");
    other_tenant(ws.path(), "sentinel", &other, "");
    let (registry, asked) = scripted("splunk", |request| Ok(done(request)));
    let (sent, stderr) = deploy(ws.path(), &release("sentinel", true), &registry);
    assert!(sent_ids(&asked).is_empty());
    for tenant in ["lab", "other"] {
        assert_eq!(
            outcome_of(&sent, tenant, GONE),
            (
                "failed".to_owned(),
                Some("Cannot find a deployment engine for sentinel".to_owned())
            ),
            "{stderr}"
        );
    }
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// The row of a retired Splunk rule names the saved search of its earlier name
/// that the delete removed too.
#[test]
fn a_retirement_row_names_the_renamed_search_it_removed() {
    let block = "  splunk:\n    status: PRODUCTION\n    query: index=main\n";
    let file = ("gone.yaml", rule("Gone search", GONE, block));
    let ws = workspace("splunk", SPLUNK_SETUP, &[file]);
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, _) = scripted("splunk", |request| {
        use opentide_connectors::connector::DeployWarning;
        let renamed = DeployWarning::new(
            opentide_connectors::splunk::RENAMED_DELETED,
            "Old name - Rule",
        );
        Ok(done(request).with_warnings(vec![renamed]))
    });
    let (sent, stderr) = deploy(ws.path(), &release("splunk", true), &registry);
    assert_eq!(
        row_of(&sent, "lab", GONE).get("removed"),
        Some(&Json::Array(vec![Json::str("Old name - Rule")])),
        "{stderr}"
    );
}

/// A delete the connector answers it kept (production's rule) is no delete:
/// the row is skipped with why, and the shard still binds the rule.
#[test]
fn a_retirement_the_connector_kept_keeps_its_binding() {
    let ws = s1_state();
    let (registry, asked) = scripted("sentinel_one", |request| {
        use opentide_connectors::connector::{DeployWarning, RULE_KEPT};
        let why = DeployWarning::new(opentide_compile::state_plan::SHARD_KEPT, "kept: why");
        Ok(done(request)
            .with_warnings(vec![why])
            .with_events(vec![DeployEvent::new(RULE_KEPT)]))
    });
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, stderr) = deploy(ws.path(), &args, &registry);
    assert_eq!(sent_ids(&asked), [("42".to_owned(), Operation::Delete)]);
    assert_eq!(
        outcome_of(&sent, "lab", GONE),
        ("skipped".to_owned(), Some("kept: why".to_owned())),
        "{stderr}"
    );
    let shard = ws
        .path()
        .join(format!(".opentide/states/deployment/{GONE}.json"));
    let text = std::fs::read_to_string(shard).unwrap_or_default();
    assert!(text.contains("\"42\""), "{text}");
}

/// In a run that cannot persist state, a retirement says when the ids other
/// rules bind cannot be read, so the connector can tell that from none.
#[test]
fn a_retirement_says_when_the_other_rules_ids_do_not_read() {
    let ws = s1_state();
    preview_only(ws.path(), "sentinel_one");
    let states = ws.path().join(".opentide/states/deployment");
    let broken = "00000000-0000-4000-8113-0000000000aa";
    std::fs::write(states.join(format!("{broken}.json")), "{").unwrap();
    let pull_request = Env::from_pairs([
        ("S1_API_TOKEN".to_owned(), "secret".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
    ]);
    let (registry, asked) = scripted("sentinel_one", |request| Ok(done(request)));
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, stderr) = deploy_in(ws.path(), &args, &registry, &pull_request);
    let asked = asked.lock().unwrap().clone();
    assert_eq!(asked.len(), 1, "{asked:?} {stderr} {:?}", sent.result);
    let why = asked[0].2.as_deref().unwrap_or_default();
    assert!(why.contains(broken), "{why:?}");
}

/// A HarfangLab YARA file looked for by its marker is not deleted when a
/// shard that does not read may bind that file to another rule.
#[test]
fn a_yara_file_is_not_deleted_while_another_rules_shard_does_not_read() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[marked_file("42")]);
    let ws = retired_yara(&server, "yara_source_id = \"yara-src\"");
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    let broken = "00000000-0000-4000-8113-0000000000aa";
    std::fs::write(states.join(format!("{broken}.json")), "{").unwrap();
    let (sent, text) = deploy(
        ws.path(),
        &release("harfanglab", true),
        &opentide_connectors::builtin(),
    );
    let got = received(&rt, &server);
    assert!(
        !got.iter().any(|request| request.starts_with("DELETE")),
        "{got:?} {text}"
    );
    assert_eq!(sent.result.exit, ExitCode::Failure, "{text}");
    assert!(text.contains(broken), "{text}");
}

/// A platform plugin, `acme`, for the runs that enable it.
struct Plugins;

struct Acme;

impl Platform for Acme {
    fn id(&self) -> &'static str {
        "acme"
    }

    fn is_plugin(&self) -> bool {
        true
    }
}

impl opentide_connectors::plugin::PluginHost for Plugins {
    fn platforms(
        &self,
    ) -> Vec<Result<Box<dyn Platform>, opentide_connectors::plugin::PluginError>> {
        vec![Ok(Box::new(Acme))]
    }
}

/// A plugin's `404` to a retirement says the rule is gone already: the row is
/// skipped, and the binding forgotten.
#[test]
fn a_plugin_retirement_answered_404_is_already_gone() {
    opentide_cli::plugins::set_host(Box::new(Plugins));
    let block = "  sentinel:\n    status: DRAFT\n";
    let file = ("kept.yaml", rule("Kept rule", KEPT, block));
    let ws = workspace("acme", "url = \"https://acme.invalid\"\n", &[file]);
    record(ws.path(), "acme", GONE, "acme-17");
    let (registry, asked) = scripted("acme", |_| {
        let gone = DeployFailure::new("tenant_refused", "no such rule").with_status(404);
        Err(DeployError::rule(gone))
    });
    let mut args = release("acme", true);
    args.all = true;
    let (sent, stderr) = deploy(ws.path(), &args, &registry);
    assert_eq!(
        sent_ids(&asked),
        [("acme-17".to_owned(), Operation::Delete)],
        "{stderr}"
    );
    assert_eq!(
        outcome_of(&sent, "lab", GONE),
        (
            "skipped".to_owned(),
            Some("already gone from the tenant".to_owned())
        ),
        "{stderr}"
    );
    let shard = format!(".opentide/states/deployment/{GONE}.json");
    assert!(!ws.path().join(shard).exists());
}

/// A retirement whose record binding cannot be forgotten once the rule is
/// deleted fails: the row and the run say the record was not updated.
#[test]
fn a_record_that_cannot_forget_a_deleted_rule_fails_the_retirement() {
    let block = "  sentinel_one:\n    status: DESIGN\n";
    let ws = workspace(
        "sentinel_one",
        S1_SETUP,
        &[("kept.yaml", rule("Kept rule", KEPT, block))],
    );
    preview_only(ws.path(), "sentinel_one");
    let folder = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&folder).unwrap();
    let record = folder.join(format!("{GONE}.json"));
    std::fs::write(
        &record,
        format!(
            "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{GONE}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \"52\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    let pull_request = Env::from_pairs(
        [
            ("S1_API_TOKEN", "secret"),
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
            (
                "INFLIGHT_CHANGE_JSON",
                r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#,
            ),
        ]
        .map(|(name, value)| (name.to_owned(), value.to_owned())),
    );
    // While the tenant deletes the rule, the record stops reading.
    let replaced = record.clone();
    let (registry, asked) = scripted("sentinel_one", move |request| {
        std::fs::write(&replaced, "{ not a record\n").unwrap();
        Ok(done(request))
    });
    let mut args = release("sentinel_one", true);
    args.all = true;
    let ((sent, stderr), log) = logged(|| deploy_in(ws.path(), &args, &registry, &pull_request));
    assert_eq!(
        sent_ids(&asked),
        [("52".to_owned(), Operation::Delete)],
        "{stderr}"
    );
    let (status, reason) = outcome_of(&sent, "lab", GONE);
    assert_eq!(status, "failed", "{stderr}");
    let reason = reason.unwrap_or_default();
    assert!(
        reason.contains("but the inflight id record could not be updated"),
        "{reason}"
    );
    assert!(log.contains("deployment_state_write_failed"), "{log}");
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// The variables of a GitLab merge request run whose diff starts at the commit
/// before the last one of *ws* (an `--all` run of a workspace with no commit
/// has none): a run that records inflight id records, for no change it names.
fn merge_request(ws: Option<&Path>) -> Env {
    let rev = |ws: &Path, spec: &str| {
        let output = isolate::command(&mut std::process::Command::new("git"))
            .args(["rev-parse", spec])
            .current_dir(ws)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let base = ws.map_or_else(String::new, |ws| rev(ws, "HEAD~1"));
    let head = ws.map_or_else(String::new, |ws| rev(ws, "HEAD"));
    Env::from_pairs(
        [
            ("S1_API_TOKEN", "secret"),
            ("HARFANGLAB_API_TOKEN", "secret"),
            ("CI", "true"),
            ("CI_PIPELINE_SOURCE", "merge_request_event"),
            ("CI_MERGE_REQUEST_DIFF_BASE_SHA", base.trim()),
            ("CI_COMMIT_SHA", head.trim()),
        ]
        .map(|(name, value)| (name.to_owned(), value.to_owned())),
    )
}

/// A SentinelOne workspace of the tenants `lab` and `other`, whose shard binds
/// `GONE` on `lab` alone, and whose inflight id record of `GONE` does not read.
fn s1_unread_record() -> tempfile::TempDir {
    let block = "  sentinel_one:\n    status: DESIGN\n";
    let ws = workspace(
        "sentinel_one",
        S1_SETUP,
        &[
            ("gone.yaml", rule("Gone rule", GONE, block)),
            ("kept.yaml", rule("Kept rule", KEPT, block)),
        ],
    );
    other_tenant(ws.path(), "sentinel_one", S1_SETUP, "");
    record(ws.path(), "sentinel_one", GONE, "52");
    let folder = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join(format!("{GONE}.json")), "{ not a record\n").unwrap();
    ws
}

/// What a retirement of `GONE` did on the tenants `lab` and `other` of
/// *ws* with *args* in *env*: nothing was sent, and each tenant's row failed
/// with the record that does not read, since what it binds is not known.
fn refused_for_every_tenant(ws: &Path, args: &Args, env: &Env) {
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let (sent, stderr) = deploy_in(ws, args, &registry, env);
    assert!(
        recorder.seen.lock().unwrap().is_empty(),
        "{:?} {stderr}",
        recorder.seen
    );
    for tenant in ["lab", "other"] {
        let (status, reason) = outcome_of(&sent, tenant, GONE);
        assert_eq!(status, "failed", "{tenant}: {stderr}");
        assert!(
            reason
                .unwrap_or_default()
                .contains("cannot be read as JSON"),
            "{tenant}: {:?}",
            sent.result
        );
    }
}

/// A rule whose file the commits deleted, and that no other file holds, has
/// its inflight id record read in a merge request run: one that does not read
/// refuses the rule on every tenant of the platform, not only the one its
/// shard binds.
#[test]
fn a_deleted_rule_whose_record_does_not_read_is_refused_on_every_tenant() {
    let ws = s1_unread_record();
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let env = merge_request(Some(ws.path()));
    refused_for_every_tenant(ws.path(), &release("sentinel_one", true), &env);
}

/// An `--all` run reads the record of a rule whose shard no file holds the
/// same way.
#[test]
fn a_rule_of_a_shard_whose_record_does_not_read_is_refused_on_every_tenant() {
    let ws = s1_unread_record();
    std::fs::remove_file(ws.path().join("objects/rules/gone.yaml")).unwrap();
    let env = merge_request(None);
    let mut args = release("sentinel_one", true);
    args.all = true;
    refused_for_every_tenant(ws.path(), &args, &env);
}

/// #4794: a Splunk delete of production's saved search names the copy an open
/// change staged under another name, so the cleanup of earlier names leaves
/// it; the tenant no copy is staged on cleans every earlier name.
#[test]
fn a_splunk_delete_beside_a_staged_copy_names_the_copy_it_leaves() {
    let query = "  splunk:\n    status: STATUS\n    query: index=main\n";
    let record = format!(
        "{{\"changes\": {{\"splunk\": {{\"production\": [{{\"number\": 42, \"platform\": \
         \"github\", \"recorded_at\": \"2026-12-24T10:15:00+00:00\", \"url\": \
         \"https://github.com/o/r/pull/42\", \"version\": 1}}]}}}}, \"object_uuid\": \"{GONE}\", \
         \"platforms\": {{\"splunk\": {{\"production\": \"Renamed\"}}}}, \"schema\": \
         \"inflight.deployment::1.0\"}}\n"
    );
    let run = pruned_beside(
        ("splunk", SPLUNK_SETUP, query),
        true,
        "REMOVED",
        Some(&record),
    );
    assert_eq!(run.tenants, ["lab", "production"], "{:?}", run.warnings);
    assert_eq!(
        run.cleanups,
        [
            RenameCleanup::All,
            RenameCleanup::Except {
                name: "Renamed".to_owned(),
                holder: "https://github.com/o/r/pull/42".to_owned(),
            },
        ]
    );
    let alone = pruned_beside(("splunk", SPLUNK_SETUP, query), true, "REMOVED", None);
    assert_eq!(alone.cleanups, [RenameCleanup::All, RenameCleanup::All]);
}

/// A deleted Splunk rule's saved search is a correlation search where the
/// tenant it is retired from runs Enterprise Security, and not where another
/// tenant does.
#[test]
fn a_deleted_splunk_rule_is_named_as_each_tenant_runs_enterprise_security() {
    let block = "  splunk:\n    status: PRODUCTION\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        SPLUNK_SETUP,
        &[("gone.yaml", rule("Gone search", GONE, block))],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    for name in ["es_a", "es_b"] {
        text.push_str(&format!(
            "\n[[tenants]]\nname = \"{name}\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\n\
             {SPLUNK_SETUP}enterprise_security = true\n"
        ));
    }
    std::fs::write(&config, text).unwrap();
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let (registry, recorder) = recorder("splunk", Vec::new());
    let (sent, stderr) = deploy(ws.path(), &release("splunk", true), &registry);
    let mut names: Vec<String> = (recorder.seen.lock().unwrap().iter())
        .map(|seen| seen.rule_id.clone())
        .collect();
    names.sort();
    assert_eq!(
        names,
        ["Gone search", "Gone search - Rule", "Gone search - Rule"],
        "{stderr} {:?}",
        sent.result
    );
}

/// What a merge request run plans for a deleted HarfangLab Sigma rule whose
/// inflight id record binds `lab` to *binding* for another change too; nothing
/// is sent, since the run cannot persist state.
fn harfanglab_plan(binding: &str) -> Vec<String> {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[]);
    let ws = workspace(
        "harfanglab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nyara_source_id = \
             \"yara-src\"\nsigma_source_id = \"sigma-src\"\n",
            server.uri()
        ),
        &[(
            "gone.yaml",
            rule(
                "Gone Sigma",
                GONE,
                "  harfanglab:\n    status: STAGING\n    sigma:\n      logsource:\n        \
                 category: process_creation\n        product: windows\n      selections:\n        \
                 - name: selection\n          field: Image\n          value: cmd.exe\n      \
                 condition: selection\n",
            ),
        )],
    );
    let folder = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(
        folder.join(format!("{GONE}.json")),
        format!(
            "{{\"changes\": {{\"harfanglab\": {{\"lab\": [{{\"number\": 42, \"platform\": \
             \"gitlab\", \"recorded_at\": \"2026-12-24T10:15:00+00:00\", \"url\": \
             \"https://gitlab.com/o/r/-/merge_requests/42\", \"version\": 1}}]}}}}, \
             \"object_uuid\": \"{GONE}\", \"platforms\": {{\"harfanglab\": {{\"lab\": \
             \"{binding}\"}}}}, \"schema\": \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    deleted_in_last_commit(ws.path(), "gone.yaml");
    let env = merge_request(Some(ws.path()));
    let (sent, text) = deploy_in(
        ws.path(),
        &release("harfanglab", true),
        &opentide_connectors::builtin(),
        &env,
    );
    let deletes = received(&rt, &server)
        .into_iter()
        .filter(|request| request.starts_with("DELETE"))
        .count();
    assert_eq!(deletes, 0, "{text}");
    assert_ne!(sent.result.exit, ExitCode::Failure, "{text}");
    let said = "binds it on harfanglab tenant \"lab\" for another pull or merge request";
    assert!(
        warnings(&sent).iter().any(|warning| warning.contains(said)),
        "{:?}",
        warnings(&sent)
    );
    planned(&sent)
}

/// A HarfangLab rule whose record binding another change holds too is not
/// this run's to retire. When the binding is the rule's own UUID, the address
/// of a Sigma rule, nothing is planned. When it is a YARA file's id, the file
/// stays and the Sigma rule the deleted block wrote, at its UUID, is planned.
#[test]
fn a_harfanglab_binding_another_change_holds_leaves_what_it_binds() {
    assert_eq!(harfanglab_plan(GONE), [] as [String; 0]);
    assert_eq!(harfanglab_plan("41"), ["lab delete"]);
}

#[path = "deploy_retire/others.rs"]
mod others;
