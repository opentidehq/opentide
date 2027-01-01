//! #6097: a pull request in one workspace of a repository never deletes what
//! another workspace deploys to the same backend, when it closes
//! (`deploy retire-staging`) or drops the rule again (`--prune`).

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::Buffer;
use isolate::git;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::Report;
use opentide_cli::commands::deploy_retire_staging as staging;
use opentide_cli::commands::deploy_send::{Args, Context, Lines, Sent, run};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployOutcome, DeployRequest, Deployer, Retired, StagedDelete,
    TenantContext,
};
use opentide_connectors::{Platform, Registry};

const R: &str = "00000000-0000-4000-8099-000000000001";
const ID: &str = "1900000000000000042";
const OWN_A: &str = "00000000-0000-4000-8099-00000000000a";
const OWN_B: &str = "00000000-0000-4000-8099-00000000000b";
const CHANGE: &str =
    r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#;

/// A rule file with one `platform` block.
fn rule(platform: &str, uuid: &str) -> String {
    let block = match platform {
        "sentinel_one" => {
            "    status: STAGING\n    condition:\n      type: Single Event\n      single_event:\n        \
             query: src.process.name = 'cmd.exe'\n    response:\n      treat_as_threat: \
             Malicious\n      network_quarantine: false\n"
        }
        _ => "    status: STAGING\n",
    };
    format!(
        "name: R {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  created: \
         2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: D.\nresponse:\n  \
         alert_severity: High\nconfigurations:\n  {platform}:\n{block}"
    )
}

/// The tenants of a workspace: `lab` taking both strategies, or `stage` taking
/// PREVIEW beside `lab` taking RELEASE, each of *setup*.
fn tenants(two: bool, setup: &str) -> String {
    let tenant = |name: &str, strategies: &str| {
        format!(
            "\n[[tenants]]\nname = \"{name}\"\nstrategies = [{strategies}]\n[tenants.setup]\n{setup}"
        )
    };
    if two {
        tenant("stage", "\"PREVIEW\"") + &tenant("lab", "\"RELEASE\"")
    } else {
        tenant("lab", "\"PREVIEW\", \"RELEASE\"")
    }
}

fn s1_setup(url: &str, account: u32) -> String {
    format!("url = \"{url}\"\naccount_id = {account}\napi_token = \"$S1_API_TOKEN\"\n")
}

const SENTINEL: &str = "resource_group = \"soc-rg\"\nworkspace_name = \"soc\"\n\
     azure_subscription_id = \"sub-0001\"\n";
const HARFANGLAB: &str = "url = \"https://hl.invalid\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n";

fn write(top: &Path, path: &str, text: &str) {
    let path = top.join(path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// A repository with the workspaces `a/` and `b/`, each with a rule of its
/// own and its tenants.
fn repository(platform: &str, a: &str, b: &str) -> tempfile::TempDir {
    let top = tempfile::tempdir().unwrap();
    for (at, tenants, uuid) in [("a", a, OWN_A), ("b", b, OWN_B)] {
        write(
            top.path(),
            &format!("{at}/.opentide/configurations/platforms/{platform}.toml"),
            &format!("[platform]\nenabled = true\nname = \"Stand-in\"\n{tenants}"),
        );
        write(
            top.path(),
            &format!("{at}/objects/rules/own.yaml"),
            &rule(platform, uuid),
        );
    }
    top
}

/// Commits everything but inflight records.
fn commit(top: &Path) {
    git(top, &["add", "-A", "--", ".", ":!a/.opentide/inflight"]);
    git(top, &["commit", "-q", "--allow-empty", "-m", "change"]);
}

/// Commits the repository as the default branch's tip.
fn tip(top: &Path) {
    git(top, &["init", "-q", "-b", "main"]);
    commit(top);
    git(top, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
}

fn shard(top: &Path, at: &str, platform: &str, id: &str) {
    write(
        top,
        &format!("{at}/.opentide/states/deployment/{R}.json"),
        &format!(
            "{{\"object_uuid\": \"{R}\", \"platforms\": {{\"{platform}\": {{\"lab\": \"{id}\"}}}}, \
             \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    );
}

/// `at/`'s inflight record of `R`: `tenant` bound to `id` for pull request 41.
fn record(top: &Path, at: &str, platform: &str, tenant: &str, id: &str) {
    write(
        top,
        &format!("{at}/.opentide/inflight/deployment/{R}.json"),
        &format!(
            "{{\"changes\": {{\"{platform}\": {{\"{tenant}\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \"{R}\", \
             \"platforms\": {{\"{platform}\": {{\"{tenant}\": \"{id}\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    );
}

fn env(pairs: &[(&str, &str)]) -> Env {
    let all = [
        ("S1_API_TOKEN", "token"),
        ("HARFANGLAB_API_TOKEN", "token"),
        ("OPENTIDE_DEFAULT_BRANCH", "main"),
        ("NO_PROXY", "*"),
    ];
    Env::from_pairs(
        (all.iter().chain(pairs)).map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
    )
}

/// The environment of pull request 41's run.
fn pull_request() -> Env {
    env(&[
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_BASE_REF", "main"),
        ("INFLIGHT_CHANGE_JSON", CHANGE),
    ])
}

/// `deploy --all --strategy <strategy>` in `a/`, in pull request 41.
fn deploy(top: &Path, platform: &str, strategy: &str, registry: &Registry) -> Sent {
    let a = top.join("a");
    let lines = Lines {
        sink: Arc::new(Mutex::new(Buffer::default())),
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
    let args = Args {
        strategies: vec![strategy.into()],
        all: true,
        prune: strategy == "RELEASE",
        platform: Some(platform.to_owned()),
        ..Args::default()
    };
    let sent = run(
        &args,
        &Context {
            repo: Some(a.to_str().unwrap()),
            env: &pull_request(),
            cwd: &a,
            proxy: None,
            interrupted: &|| false,
            now: "2026-12-22T00:00:00Z".parse().unwrap(),
            registry,
            lines,
            debug: false,
        },
    );
    assert_eq!(sent.result.exit, ExitCode::Success, "{:?}", sent.result);
    sent
}

/// `deploy retire-staging --closed-unmerged 41` in `a/`, on the default branch.
fn retire(top: &Path, registry: &Registry) -> Report {
    let a = top.join("a");
    let env = env(&[]);
    staging::report(
        &staging::Args {
            closed_unmerged: vec![41],
            forge: Some("github".into()),
            change_states: None,
        },
        &staging::Context {
            repo: Some(a.to_str().unwrap()),
            env: &env,
            cwd: &a,
            proxy: None,
            interrupted: &|| false,
            registry,
            now: "2026-12-22T12:00:00Z".parse().unwrap(),
        },
    )
}

/// The outcome and reason `report` gives the id *id*.
fn entry(report: &Report, id: &str) -> (String, String) {
    let Some(Json::Array(entries)) = report.outcome.data.get("staging_retired") else {
        panic!("{report:?}")
    };
    let text = |entry: &Json, key: &str| {
        (entry.get(key).and_then(Json::as_str))
            .unwrap_or_default()
            .to_owned()
    };
    let entry = (entries.iter())
        .find(|entry| text(entry, "id") == id)
        .unwrap_or_else(|| panic!("no {id}: {report:?}"));
    (text(entry, "outcome"), text(entry, "reason"))
}

/// A platform whose tenants delete any staged copy asked of them.
struct Fake {
    id: &'static str,
    deleted: Arc<Mutex<Vec<String>>>,
}

impl Platform for Fake {
    fn id(&self) -> &'static str {
        self.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

impl Deployer for Fake {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.deleted.lock().unwrap().push(request.rule_id.clone());
        let operation = request.operation;
        Box::pin(async move { Ok(DeployOutcome::new(None, operation)) })
    }

    fn retires_staged(&self) -> bool {
        true
    }

    fn retire_staged<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        self.deleted.lock().unwrap().push(request.id().to_owned());
        Box::pin(async { Ok(Retired::Deleted) })
    }
}

fn fake(id: &'static str) -> (Registry, Arc<Mutex<Vec<String>>>) {
    let deleted = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Fake {
            id,
            deleted: Arc::clone(&deleted),
        }))
        .unwrap();
    (registry, deleted)
}

/// A SentinelOne console that holds `R`'s rule [`ID`] of account 1001, and
/// every request it saw.
struct Console1 {
    _rt: tokio::runtime::Runtime,
    server: wiremock::MockServer,
    calls: Arc<Mutex<Vec<String>>>,
}

fn console() -> Console1 {
    let calls: Arc<Mutex<Vec<String>>> = Arc::default();
    let seen = Arc::clone(&calls);
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(move |request: &wiremock::Request| {
                let method = request.method.to_string();
                seen.lock().unwrap().push(method.clone());
                let held = serde_json::json!({"id": ID, "accountId": "1001",
                    "description": format!("D.\nopentide: {R}")});
                let body = match method.as_str() {
                    "GET" => {
                        serde_json::json!({"data": [held], "pagination": {"nextCursor": null}})
                    }
                    "PUT" => serde_json::json!({"data": {"id": ID}}),
                    "POST" => serde_json::json!({"data": {"id": "1900000000000000099"}}),
                    _ => serde_json::json!({"data": {"affected": 1}}),
                };
                wiremock::ResponseTemplate::new(200).set_body_json(body)
            })
            .mount(&server),
    );
    Console1 {
        _rt: rt,
        server,
        calls,
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Change {
    /// The pull request moves `R` from `b/` to `a/`.
    Move,
    /// It adds a copy in `a/`.
    Copy,
    /// Both already have it, and it edits `a/`'s.
    Edit,
}

/// The pull request of `change`: its PREVIEW deploy in `a/` adopts `b/`'s live
/// rule by its marker, and records it.
fn adopted(change: Change, two: bool, console: &Console1) -> tempfile::TempDir {
    let setup = tenants(two, &s1_setup(&console.server.uri(), 1001));
    let top = repository("sentinel_one", &setup, &setup);
    let r = rule("sentinel_one", R);
    write(top.path(), "b/objects/rules/r.yaml", &r);
    if change == Change::Edit {
        write(top.path(), "a/objects/rules/r.yaml", &r);
    }
    shard(top.path(), "b", "sentinel_one", ID);
    tip(top.path());
    git(top.path(), &["checkout", "-q", "-b", "pr"]);
    match change {
        Change::Move => {
            git(
                top.path(),
                &["mv", "b/objects/rules/r.yaml", "a/objects/rules/r.yaml"],
            );
        }
        Change::Copy => write(top.path(), "a/objects/rules/r.yaml", &r),
        Change::Edit => write(
            top.path(),
            "a/objects/rules/r.yaml",
            &r.replace("D.", "Edited."),
        ),
    }
    commit(top.path());
    deploy(
        top.path(),
        "sentinel_one",
        "PREVIEW",
        &opentide_connectors::builtin(),
    );
    let record = top
        .path()
        .join(format!("a/.opentide/inflight/deployment/{R}.json"));
    assert!(std::fs::read_to_string(record).unwrap().contains(ID));
    top
}

fn deletes(console: &Console1) -> usize {
    let calls = console.calls.lock().unwrap();
    calls.iter().filter(|method| *method == "DELETE").count()
}

#[test]
fn a_closed_pull_request_keeps_the_rule_another_workspace_deployed() {
    for change in [Change::Move, Change::Copy, Change::Edit] {
        for two in [false, true] {
            let console = console();
            let top = adopted(change, two, &console);
            git(top.path(), &["checkout", "-q", "main"]);
            let report = retire(top.path(), &opentide_connectors::builtin());
            assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
            let (outcome, reason) = entry(&report, ID);
            assert_eq!(outcome, "left", "{change:?} {two}: {report:?}");
            // `a/`'s own default branch deploys `Edit`'s, which is asked first.
            if change != Change::Edit {
                let expected = "bound elsewhere: the deployment state of the workspace b/ of the \
                     repository binds it on the same backend (its tenant \"lab\")";
                assert_eq!(reason, expected, "{change:?} {two}");
            }
            assert_eq!(deletes(&console), 0, "{change:?} {two}");
        }
    }
}

#[test]
fn a_pull_request_that_drops_the_file_again_prunes_no_rule_another_workspace_deployed() {
    for change in [Change::Move, Change::Copy, Change::Edit] {
        for two in [false, true] {
            let console = console();
            let top = adopted(change, two, &console);
            std::fs::remove_file(top.path().join("a/objects/rules/r.yaml")).unwrap();
            commit(top.path());
            let sent = deploy(
                top.path(),
                "sentinel_one",
                "RELEASE",
                &opentide_connectors::builtin(),
            );
            assert_eq!(deletes(&console), 0, "{change:?} {two}: {:?}", sent.result);
            let tenant = if two { "stage" } else { "lab" };
            let said = format!(
                "rule {R} has no file and is not retired from sentinel_one tenant {tenant:?}: the \
                 deployment state of the workspace b/ of the repository binds its id on the same \
                 backend (its tenant \"lab\")"
            );
            assert!(
                sent.result.warnings.contains(&said),
                "{:?}",
                sent.result.warnings
            );
        }
    }
}

/// A repository where `a/`'s record binds `R` to *id*, on the default branch,
/// *change* made before it is committed.
fn closed(
    platform: &str,
    (a, b): (&str, &str),
    id: &str,
    change: impl FnOnce(&Path),
) -> tempfile::TempDir {
    let top = repository(platform, a, b);
    change(top.path());
    tip(top.path());
    record(top.path(), "a", platform, "lab", id);
    top
}

/// `retire-staging` deletes *id*.
fn assert_deleted(top: &Path, platform: &'static str, id: &str) {
    let (registry, deleted) = fake(platform);
    let report = retire(top, &registry);
    assert_eq!(*deleted.lock().unwrap(), [id], "{report:?}");
}

/// `retire-staging` leaves *id* as bound elsewhere, for *why*, and forgets it.
fn assert_elsewhere(top: &Path, platform: &'static str, id: &str, why: &str) {
    let (registry, deleted) = fake(platform);
    let report = retire(top, &registry);
    assert_eq!(*deleted.lock().unwrap(), [] as [String; 0], "{report:?}");
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(
        entry(&report, id),
        ("left".to_owned(), format!("bound elsewhere: {why}"))
    );
    let record = top.join(format!("a/.opentide/inflight/deployment/{R}.json"));
    assert!(!record.exists(), "{report:?}");
}

/// `retire-staging` cannot tell: nothing is sent, the record stays and the run
/// fails, saying *why*.
fn assert_unknown(top: &Path, platform: &'static str, why: &str) {
    let (registry, deleted) = fake(platform);
    let report = retire(top, &registry);
    assert_eq!(*deleted.lock().unwrap(), [] as [String; 0], "{report:?}");
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(format!("{report:?}").contains(why), "{report:?}");
    let record = top.join(format!("a/.opentide/inflight/deployment/{R}.json"));
    assert!(record.exists(), "{report:?}");
}

#[test]
fn only_a_binding_on_the_same_backend_is_another_workspaces() {
    let lab = tenants(false, &s1_setup("https://s1.invalid", 1001));
    let apart = tenants(false, &s1_setup("https://s1.invalid", 1002));
    let open = tenants(false, &s1_setup("$OTHER_S1_URL", 1001));
    let bound = |top: &Path| shard(top, "b", "sentinel_one", ID);
    let top = closed("sentinel_one", (&lab, &apart), ID, bound);
    assert_deleted(top.path(), "sentinel_one", ID);
    let top = closed("sentinel_one", (&lab, &open), ID, bound);
    assert_elsewhere(
        top.path(),
        "sentinel_one",
        ID,
        "the deployment state of the workspace b/ of the repository binds it on what may be the \
         same backend (its tenant \"lab\")",
    );
    // Another id of the same rule is not this one, and its file alone says
    // nothing of an id the tenant gave.
    let top = closed("sentinel_one", (&lab, &lab), ID, |top| {
        write(top, "b/objects/rules/r.yaml", &rule("sentinel_one", R));
        shard(top, "b", "sentinel_one", "60");
    });
    assert_deleted(top.path(), "sentinel_one", ID);
}

/// Another workspace's inflight record owns an id as this one's do.
#[test]
fn a_binding_of_another_workspaces_record_keeps_the_id() {
    let lab = tenants(false, &s1_setup("https://s1.invalid", 1001));
    let top = closed("sentinel_one", (&lab, &lab), ID, |top| {
        record(top, "b", "sentinel_one", "lab", ID);
    });
    assert_elsewhere(
        top.path(),
        "sentinel_one",
        ID,
        "the deployment state of the workspace b/ of the repository binds it on the same backend \
         (its tenant \"lab\")",
    );
}

#[test]
fn another_workspace_that_cannot_be_read_keeps_the_entry_and_fails_the_run() {
    let lab = tenants(false, &s1_setup("https://s1.invalid", 1001));
    let top = closed("sentinel_one", (&lab, &lab), ID, |top| {
        write(
            top,
            &format!("b/.opentide/states/deployment/{R}.json"),
            "{ not a shard\n",
        );
    });
    assert_unknown(
        top.path(),
        "sentinel_one",
        "the deployment state of the workspace b/ of the repository cannot be read",
    );
    let top = closed("sentinel_one", (&lab, "[[tenants\n"), ID, |_| {});
    assert_unknown(
        top.path(),
        "sentinel_one",
        "the workspace b/ of the repository has a configuration that does not load",
    );
    let top = closed("sentinel_one", (&lab, &lab), ID, |_| {});
    std::fs::remove_dir_all(top.path().join("b")).unwrap();
    assert_unknown(
        top.path(),
        "sentinel_one",
        "the workspace b/ of the repository has configuration files in the checked-out commit",
    );
}

/// A platform that keeps no id derives a rule's address in every workspace:
/// the one that holds the rule deploys it there.
#[test]
fn an_address_another_workspace_derives_is_kept() {
    let lab = tenants(false, SENTINEL);
    let held = |top: &Path| write(top, "b/objects/rules/r.yaml", &rule("sentinel", R));
    for (two, tenant) in [(false, "lab"), (true, "stage")] {
        let both = tenants(two, SENTINEL);
        let top = closed("sentinel", (&both, &both), R, held);
        assert_elsewhere(
            top.path(),
            "sentinel",
            R,
            &format!(
                "the workspace b/ of the repository holds the rule and deploys to the same \
                 backend (its tenant {tenant:?})"
            ),
        );
    }
    let apart = tenants(false, &SENTINEL.replace("soc-rg", "other-rg"));
    let top = closed("sentinel", (&lab, &apart), R, held);
    assert_deleted(top.path(), "sentinel", R);
    let top = closed("sentinel", (&lab, &lab), R, |_| {});
    assert_deleted(top.path(), "sentinel", R);
    let top = closed("sentinel", (&lab, &lab), R, |top| {
        write(top, "b/objects/rules/r.yaml", "configurations: [\n");
    });
    assert_unknown(
        top.path(),
        "sentinel",
        "the workspace b/ of the repository has a file that cannot be read, so may hold the rule",
    );
}

/// A HarfangLab Sigma rule's address is its uuid, which no state holds.
#[test]
fn a_harfanglab_sigma_address_another_workspace_deploys_is_kept() {
    let lab = tenants(false, HARFANGLAB);
    let held = |top: &Path| write(top, "b/objects/rules/r.yaml", &rule("harfanglab", R));
    let top = closed("harfanglab", (&lab, &lab), R, held);
    assert_elsewhere(
        top.path(),
        "harfanglab",
        R,
        "the workspace b/ of the repository holds the rule and deploys to the same backend (its \
         tenant \"lab\")",
    );
    // A YARA file's id is the tenant's own: the rule's file says nothing of it.
    let top = closed("harfanglab", (&lab, &lab), "41", held);
    assert_deleted(top.path(), "harfanglab", "41");
}

/// A pull request that moves a Sigma rule here and drops it again leaves it
/// where production deploys the other workspace from.
#[test]
fn a_moved_and_dropped_sigma_rule_is_not_pruned() {
    // Production's own tenant keeps such an address already: a staging one.
    let lab = tenants(false, HARFANGLAB).replace(", \"RELEASE\"", "");
    for (at_tip, kept) in [(true, true), (false, false)] {
        let top = repository("harfanglab", &lab, &lab);
        let r = rule("harfanglab", R);
        if at_tip {
            write(top.path(), "b/objects/rules/r.yaml", &r);
        }
        tip(top.path());
        git(top.path(), &["checkout", "-q", "-b", "pr"]);
        if at_tip {
            std::fs::remove_file(top.path().join("b/objects/rules/r.yaml")).unwrap();
        }
        commit(top.path());
        record(top.path(), "a", "harfanglab", "lab", R);
        let (registry, deleted) = fake("harfanglab");
        let sent = deploy(top.path(), "harfanglab", "RELEASE", &registry);
        let deleted = deleted.lock().unwrap();
        assert_eq!(
            deleted.contains(&R.to_owned()),
            !kept,
            "{:?}",
            sent.result.warnings
        );
    }
}

/// A shard of another workspace that does not read may bind the id.
#[test]
fn a_prune_keeps_the_id_another_workspaces_unreadable_state_may_bind() {
    let lab = tenants(false, &s1_setup("https://s1.invalid", 1001));
    let top = repository("sentinel_one", &lab, &lab);
    write(
        top.path(),
        &format!("b/.opentide/states/deployment/{R}.json"),
        "{ not a shard\n",
    );
    tip(top.path());
    record(top.path(), "a", "sentinel_one", "lab", ID);
    let (registry, deleted) = fake("sentinel_one");
    let sent = deploy(top.path(), "sentinel_one", "RELEASE", &registry);
    assert!(!deleted.lock().unwrap().contains(&ID.to_owned()));
    let said = format!(
        "rule {R} has no file and is not retired from sentinel_one tenant \"lab\": the deployment \
         state of the workspace b/ of the repository does not read, so may bind its id on the \
         same backend (its tenant \"lab\"). Fix the file"
    );
    assert!(
        sent.result.warnings.contains(&said),
        "{:?}",
        sent.result.warnings
    );
}
