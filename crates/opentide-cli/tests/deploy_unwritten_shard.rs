//! `opentide deploy` from a pull request while production's write-back is
//! missing, end to end (#4597): production created the rule on a tenant that
//! takes both `PREVIEW` and `RELEASE`, and no shard says so. A pull request
//! finds production's rule by its marker and records it. It may update that
//! rule in place; it never deletes it to replace it, on Sysdig (a rename) or
//! CrowdStrike (a stop bound removed), nor to remove it (a `DELETION` status, or
//! `--prune` once its file is gone, #4763). What the target branch deploys there
//! tells it whose the rule is; on a push without `RELEASE`, the pushed commit.
//! Every answer of the tenants is synthetic.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};

use opentide_cassette::cassette::Body;
use opentide_cassette::{Cassette, Mode, Proxy, Redaction};
use opentide_cli::commands::deploy_send::{Args, Context, Lines, Sent, run};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use serde_json::{Value, json};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const UUID: &str = "00000000-0000-4000-8099-000000000611";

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

/// The rule's file: its *platform* block at *status* with the lines *block*.
fn rule(name: &str, platform: &str, status: &str, block: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  created: \
         2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\nresponse:\n  \
         alert_severity: High\nconfigurations:\n  {platform}:\n    schema: \
         platform::{platform}::1.0\n    status: {status}\n{block}"
    )
}

fn write_rule(ws: &Path, text: &str) {
    std::fs::write(ws.join("objects/rules/a.yaml"), text).unwrap();
}

/// The file of a rule of no platform: the rules folder is never empty, at the
/// tip or in the change.
const BYSTANDER: &str = "name: Bystander\nmetadata:\n  uuid: \
    00000000-0000-4000-8099-000000000612\n  schema: rule::1.0\n  version: 1\n  created: \
    2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\nresponse:\n  \
    alert_severity: High\nconfigurations: {}\n";

const PROMOTION_OFF: &str = "[promotion]\nenabled = false\n";

/// Commits *ws* as `main`, which `origin/main` names too.
fn commit(ws: &Path) {
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "--allow-empty", "-m", "tip"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
}

/// Turns `[promotion]` off in *ws*.
fn promotion_off(ws: &Path) {
    std::fs::write(
        ws.join(".opentide/configurations/deployment.toml"),
        PROMOTION_OFF,
    )
    .unwrap();
}

/// A workspace whose *platform* tenant `lab`, of *setup*, takes `PREVIEW` and
/// `RELEASE`. `origin/main` holds the rule as *tip* writes it; `None`: not the
/// rule.
fn workspace(platform: &str, setup: &str, tip: Option<&str>) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(ws.join("objects/rules")).unwrap();
    std::fs::write(
        platforms.join(format!("{platform}.toml")),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"lab\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n{setup}"
        ),
    )
    .unwrap();
    std::fs::write(ws.join("objects/rules/bystander.yaml"), BYSTANDER).unwrap();
    if let Some(tip) = tip {
        write_rule(ws, tip);
    }
    git(ws, &["init", "-q", "-b", "main"]);
    commit(ws);
    dir
}

/// Where a run is: pull request 41 to `main`, or a push to a branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    PullRequest,
    Push(&'static str),
}

/// *place*'s CI and *env*; the pull request's event is written in *events*.
fn environment(place: Place, events: &Path, env: &[(String, String)]) -> Env {
    let event = events.join("event.json");
    let (name, branch, text) = match place {
        Place::PullRequest => (
            "pull_request",
            ("GITHUB_BASE_REF", "main".to_owned()),
            "{\"pull_request\": {\"number\": 41, \"html_url\": \
             \"https://github.com/o/r/pull/41\"}}",
        ),
        Place::Push(branch) => (
            "push",
            ("GITHUB_REF", format!("refs/heads/{branch}")),
            "{\"repository\": {\"default_branch\": \"main\"}}",
        ),
    };
    std::fs::write(&event, text).unwrap();
    Env::from_pairs(
        [
            ("GITHUB_ACTIONS", "true".to_owned()),
            ("GITHUB_EVENT_NAME", name.to_owned()),
            ("GITHUB_EVENT_PATH", event.to_str().unwrap().to_owned()),
            branch,
        ]
        .into_iter()
        .map(|(name, value)| (name.to_owned(), value))
        .chain(env.iter().cloned()),
    )
}

/// A push of pull request 41 to `main`: `--strategy PREVIEW --all`.
fn push(ws: &Path, platform: &str, env: &[(String, String)]) -> Sent {
    send(ws, platform, env, Place::PullRequest, "PREVIEW", false)
}

/// `--strategy` *strategy* `--all`, with `--prune` when *prune*, in *place*.
fn send(
    ws: &Path,
    platform: &str,
    env: &[(String, String)],
    place: Place,
    strategy: &str,
    prune: bool,
) -> Sent {
    let events = tempfile::tempdir().unwrap();
    let env = environment(place, events.path(), env);
    let args = Args {
        strategies: vec![strategy.into()],
        all: true,
        prune,
        platform: Some(platform.to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let lines = Lines {
        sink: Arc::new(Mutex::new(Vec::<u8>::new())),
        console: Console {
            colour: Colour::None,
            width: None,
        },
        silent: true,
        quiet: true,
        progress: false,
        terminal: false,
        live: None,
    };
    run(
        &args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted: &|| false,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry: &opentide_connectors::builtin(),
            lines,
            debug: false,
        },
    )
}

/// The real run's row of the rule: its status and its reason.
fn outcome(sent: &Sent) -> (String, String) {
    let Some(Json::Array(rows)) = sent.result.get("results") else {
        panic!("no results: {sent:?}")
    };
    let row = (rows.iter())
        .find(|row| row.get("id").and_then(Json::as_str) == Some(UUID))
        .unwrap_or_else(|| panic!("no row: {rows:?}"));
    let text = |key| {
        row.get(key)
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    (text("status"), text("reason"))
}

/// The dry run of a pull request's `--strategy RELEASE --all` run, with
/// `--prune` when *prune*: whether its row of the rule is `kept`, and the
/// document as text.
fn dry_run(ws: &Path, platform: &str, env: &[(String, String)], prune: bool) -> (bool, String) {
    let events = tempfile::tempdir().unwrap();
    let env: Vec<(String, String)> = (isolate::env().into_iter())
        .chain(env.iter().cloned())
        .collect();
    let env = environment(Place::PullRequest, events.path(), &env);
    let mut words = vec!["--json", "deploy", "--platform", platform, "--all"];
    words.extend(["--strategy", "RELEASE", "--keep-deprecated", "--dry-run"]);
    words.extend(prune.then_some("--prune"));
    let words: Vec<String> = words.into_iter().map(str::to_owned).collect();
    let host = opentide_cli::Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: Arc::new(Mutex::new(Vec::<u8>::new())),
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    opentide_cli::run(&words, &env, &host, &mut out, &mut err);
    let text = String::from_utf8(out).unwrap();
    let document: Value = serde_json::from_str(&text).unwrap();
    let rows = document["changes"].as_array().cloned().unwrap_or_default();
    let row = (rows.iter())
        .find(|row| row["uuid"] == UUID)
        .unwrap_or_else(|| panic!("no row: {text}"));
    assert_eq!(row["action"], "delete", "{text}");
    (row["kept"] == true, text)
}

/// The rule's inflight id record, `null` without one.
fn record(ws: &Path) -> Value {
    std::fs::read_to_string(ws.join(format!(".opentide/inflight/deployment/{UUID}.json")))
        .map_or(Value::Null, |text| serde_json::from_str(&text).unwrap())
}

/// A Sysdig tenant with the policy 7, which holds every rule at first.
struct Sysdig {
    rt: tokio::runtime::Runtime,
    server: MockServer,
    rules: Arc<Mutex<BTreeMap<i64, Value>>>,
}

impl Sysdig {
    /// Holding the rule 42, `Old`, with the rule's marker, when *held*.
    fn new(held: bool) -> Self {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(MockServer::start());
        let mut rules = BTreeMap::new();
        let mut names = Vec::new();
        if held {
            rules.insert(
                42,
                json!({"id": 42, "name": "Old", "description": "", "version": 3,
                    "tags": [format!("opentide_uuid:{UUID}")],
                    "details": {"ruleType": "FALCO", "append": false, "source": "syscall",
                        "condition": {"condition": "evt.type = open", "components": []},
                        "output": "x", "priority": "warning"}}),
            );
            names.push("Old");
        }
        let rules = Arc::new(Mutex::new(rules));
        let policy = Mutex::new(json!({"id": 7, "name": "lab policy", "type": "falco",
            "version": 1, "ruleNames": names,
            "rules": names.iter().map(|name| json!({"ruleName": name, "enabled": true}))
                .collect::<Vec<_>>()}));
        let stand = Arc::clone(&rules);
        rt.block_on(
            Mock::given(wiremock::matchers::any())
                .respond_with(move |request: &Request| {
                    answer(
                        &mut stand.lock().unwrap(),
                        &mut policy.lock().unwrap(),
                        request,
                    )
                })
                .mount(&server),
        );
        Self { rt, server, rules }
    }

    fn setup(&self) -> String {
        format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            self.server.uri()
        )
    }

    fn push(&self, ws: &Path) -> Sent {
        push(ws, "sysdig", &sysdig_env())
    }

    /// The pull request's `--strategy RELEASE --all`, which removes a rule at
    /// the status that says so.
    fn remove(&self, ws: &Path) -> Sent {
        let place = Place::PullRequest;
        send(ws, "sysdig", &sysdig_env(), place, "RELEASE", false)
    }

    fn held(&self) -> Vec<i64> {
        self.rules.lock().unwrap().keys().copied().collect()
    }

    fn calls(&self) -> Vec<String> {
        self.rt
            .block_on(self.server.received_requests())
            .unwrap()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    }
}

fn sysdig_env() -> Vec<(String, String)> {
    vec![("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]
}

/// Sysdig's answer: a rule keeps its name on update, each write raises the
/// version, and a create takes the next id.
fn answer(
    rules: &mut BTreeMap<i64, Value>,
    policy: &mut Value,
    request: &Request,
) -> ResponseTemplate {
    let ok = |body: &Value| ResponseTemplate::new(200).set_body_json(body);
    let path = request.url.path();
    let verb = request.method.as_str();
    let id = path
        .strip_prefix("/api/secure/rules/")
        .and_then(|id| id.parse::<i64>().ok());
    match (verb, path, id) {
        ("GET", "/api/secure/rules/groups", _) => {
            let name = (request.url.query_pairs())
                .find(|(key, _)| key == "name")
                .map(|(_, value)| value.into_owned())
                .unwrap_or_default();
            let named: Vec<&Value> = rules
                .values()
                .filter(|rule| rule["name"] == *name)
                .collect();
            ok(&json!(named))
        }
        ("POST", "/api/secure/rules", _) => {
            let id = rules.keys().max().copied().unwrap_or(49) + 1;
            let mut rule: Value = request.body_json().unwrap();
            rule["id"] = id.into();
            rule["version"] = 1.into();
            rules.insert(id, rule.clone());
            ok(&rule)
        }
        ("GET", "/api/v2/policies", _) => ok(&json!([*policy])),
        ("GET", "/api/v2/policies/7", _) => ok(policy),
        ("PUT", "/api/v2/policies/7", _) => {
            let version = policy["version"].as_i64().unwrap() + 1;
            *policy = request.body_json().unwrap();
            policy["version"] = version.into();
            ok(policy)
        }
        (_, _, Some(id)) if rules.contains_key(&id) => match verb {
            "GET" => ok(&rules[&id]),
            "DELETE" => {
                rules.remove(&id);
                ResponseTemplate::new(204)
            }
            _ => {
                let mut rule: Value = request.body_json().unwrap();
                rule["name"] = rules[&id]["name"].clone();
                rule["version"] = (rules[&id]["version"].as_i64().unwrap() + 1).into();
                rules.insert(id, rule.clone());
                ok(&rule)
            }
        },
        _ => ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#),
    }
}

fn sysdig_rule(name: &str, status: &str) -> String {
    rule(
        name,
        "sysdig",
        status,
        "    condition: spawned_process and container\n    tags: [container]\n    policies: [7]\n",
    )
}

/// A first push finds production's rule 42 by its marker and updates it in
/// place; a second renames the block. The new rule is made beside 42, which
/// stays, whether the tip has the rule at its promoted status or at the one it
/// was merged at. A third push, back under the old name, takes 42 again and
/// deletes the change's own rule. A rule the tip does not have is the change's
/// alone: its rename deletes the old one.
#[test]
fn a_sysdig_rename_keeps_productions_rule_while_its_shard_is_not_written() {
    for (tip, status) in [(true, "PRODUCTION"), (true, "STAGING"), (false, "")] {
        let case = format!("{tip} {status}");
        let sysdig = Sysdig::new(tip);
        let old = sysdig_rule("Old", status);
        let ws = workspace("sysdig", &sysdig.setup(), tip.then_some(old.as_str()));
        write_rule(ws.path(), &sysdig_rule("Old", "DEVELOPMENT"));
        let sent = sysdig.push(ws.path());
        assert_eq!(sent.result.exit, ExitCode::Success, "{case}: {sent:?}");
        let first = sysdig.held();
        let [own] = first[..] else {
            panic!("{case}: {first:?}")
        };
        assert_eq!(own == 42, tip, "{case}");
        assert_eq!(
            record(ws.path())["platforms"]["sysdig"]["lab"]["id"],
            own.to_string(),
            "{case}"
        );

        write_rule(ws.path(), &sysdig_rule("New", "DEVELOPMENT"));
        let sent = sysdig.push(ws.path());
        assert_eq!(sent.result.exit, ExitCode::Success, "{case}: {sent:?}");
        let bound = record(ws.path())["platforms"]["sysdig"]["lab"].clone();
        assert_eq!(bound["name"], "New", "{case}");
        if !tip {
            assert_eq!(sysdig.held(), [own + 1], "{case}");
            assert_eq!(bound.get("replaces"), None, "{case}");
            continue;
        }
        assert_eq!(sysdig.held(), [42, 43], "{case}: {:?}", sysdig.calls());
        assert_eq!(bound["replaces"], "42", "{case}");

        write_rule(ws.path(), &sysdig_rule("Old", "DEVELOPMENT"));
        let sent = sysdig.push(ws.path());
        assert_eq!(sent.result.exit, ExitCode::Success, "{case}: {sent:?}");
        assert_eq!(sysdig.held(), [42], "{case}: {:?}", sysdig.calls());
    }
}

/// A copy another change uses too, where production has none: a rename makes the
/// new rule for both and deletes the old one, in the first run, whether that
/// change is open or merged (#4782). A removal keeps it for the other change.
#[test]
fn a_sysdig_rename_replaces_a_copy_two_changes_share() {
    for merged in [false, true] {
        let sysdig = Sysdig::new(false);
        let ws = workspace("sysdig", &sysdig.setup(), None);
        let ws = ws.path();
        write_rule(ws, &sysdig_rule("Old", "DEVELOPMENT"));
        assert_eq!(sysdig.push(ws).result.exit, ExitCode::Success);
        let own = sysdig.held()[0];

        let mut shared = record(ws);
        let list = shared["changes"]["sysdig"]["lab"].as_array_mut().unwrap();
        let mut other = list[0].clone();
        other["number"] = 42.into();
        other["url"] = "https://github.com/o/r/pull/42".into();
        if merged {
            other["merged"] = true.into();
        }
        list.push(other);
        let path = ws.join(format!(".opentide/inflight/deployment/{UUID}.json"));
        std::fs::write(path, shared.to_string()).unwrap();

        write_rule(ws, &sysdig_rule("New", "DEVELOPMENT"));
        let sent = sysdig.push(ws);
        assert_eq!(sent.result.exit, ExitCode::Success, "{merged}: {sent:?}");
        assert_eq!(sysdig.held(), [own + 1], "{merged}: {:?}", sysdig.calls());

        write_rule(ws, &sysdig_rule("New", "REMOVED"));
        let sent = sysdig.remove(ws);
        assert_eq!(outcome(&sent).0, "skipped", "{merged}: {sent:?}");
        assert_eq!(sysdig.held(), [own + 1], "{merged}: {:?}", sysdig.calls());
    }
}

/// The shard of the rule *uuid*, which binds the Sysdig rule 42.
fn sysdig_shard(uuid: &str) -> String {
    format!(
        "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"sysdig\": {{\"lab\": {{\"id\": \"42\", \
         \"name\": \"Old\", \"policies\": [7]}}}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
    )
}

/// A production run deletes the rule its own shard binds, also beside another
/// rule's state that does not read. Where that state binds the id too, it says
/// it failed until somebody repairs it.
#[test]
fn a_production_delete_goes_by_its_own_shard() {
    const OTHER: &str = "00000000-0000-4000-8099-000000000613";
    for (text, goes) in [("{".to_owned(), true), (sysdig_shard(OTHER), false)] {
        let sysdig = Sysdig::new(true);
        let ws = workspace("sysdig", &sysdig.setup(), None);
        let ws = ws.path();
        let shards = ws.join(".opentide/states/deployment");
        std::fs::create_dir_all(&shards).unwrap();
        std::fs::write(shards.join(format!("{UUID}.json")), sysdig_shard(UUID)).unwrap();
        let other = shards.join(format!("{OTHER}.json"));
        std::fs::write(&other, text).unwrap();
        write_rule(ws, &sysdig_rule("Old", "REMOVED"));
        commit(ws);
        let run = || {
            let place = Place::Push("main");
            send(ws, "sysdig", &sysdig_env(), place, "RELEASE", false)
        };
        let sent = run();
        assert_eq!(sysdig.held().is_empty(), goes, "{sent:?}");
        if goes {
            assert_eq!(outcome(&sent).0, "deployed", "{sent:?}");
            continue;
        }
        assert_eq!(outcome(&sent).0, "failed", "{sent:?}");
        assert_ne!(sent.result.exit, ExitCode::Success);
        let error = sent.result.get("error").and_then(Json::as_str);
        assert!(error.is_some_and(|error| error.contains("another rule")));

        std::fs::remove_file(&other).unwrap();
        let sent = run();
        assert_eq!(sent.result.exit, ExitCode::Success, "{sent:?}");
        assert!(sysdig.held().is_empty(), "{:?}", sysdig.calls());
    }
}

/// A pull request deletes nothing while another rule's state does not read:
/// it may be what names the rule production's. The failure names the file.
#[test]
fn a_pull_requests_delete_waits_for_state_that_does_not_read() {
    const OTHER: &str = "00000000-0000-4000-8099-000000000613";
    let sysdig = Sysdig::new(false);
    let ws = workspace("sysdig", &sysdig.setup(), None);
    let ws = ws.path();
    write_rule(ws, &sysdig_rule("Old", "DEVELOPMENT"));
    assert_eq!(sysdig.push(ws).result.exit, ExitCode::Success);
    let own = sysdig.held();
    let shards = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(shards.join(format!("{OTHER}.json")), "{").unwrap();
    for (name, status) in [("Old", "REMOVED"), ("New", "DEVELOPMENT")] {
        write_rule(ws, &sysdig_rule(name, status));
        let sent = if status == "REMOVED" {
            sysdig.remove(ws)
        } else {
            sysdig.push(ws)
        };
        assert_eq!(outcome(&sent).0, "failed", "{sent:?}");
        let error = sent.result.get("error").and_then(Json::as_str);
        assert!(error.is_some_and(|error| error.contains(OTHER)), "{sent:?}");
        assert_eq!(sysdig.held(), own, "{name}: {:?}", sysdig.calls());
    }
}

/// The renames in the other order (#4883): the first push already has another
/// name, so it makes the change's own rule 43. The second, under production's
/// name, finds 42 by its marker, and nothing says which of the two is
/// production's. No push after it deletes either, whatever the name, nor does
/// a removal.
#[test]
fn a_sysdig_rename_from_a_rule_it_found_keeps_productions() {
    for names in [
        &["New", "Old"][..],
        &["New", "Old", "New", "Old", "New"],
        &["New", "Old", "Newer", "Old", "Newer"],
    ] {
        let sysdig = Sysdig::new(true);
        let tip = sysdig_rule("Old", "PRODUCTION");
        let ws = workspace("sysdig", &sysdig.setup(), Some(&tip));
        let ws = ws.path();
        for (at, name) in names.iter().enumerate() {
            write_rule(ws, &sysdig_rule(name, "DEVELOPMENT"));
            let sent = sysdig.push(ws);
            let case = format!("{names:?} {at}: {:?}", sysdig.calls());
            assert_eq!(sent.result.exit, ExitCode::Success, "{case}: {sent:?}");
            let held = sysdig.held();
            assert!(held.starts_with(&[42, 43]), "{case}: {held:?}");
        }
        for removal in [Removal::Status, Removal::Prune] {
            removal.write(ws, &|status| sysdig_rule("Old", status));
            let prune = removal == Removal::Prune;
            let place = Place::PullRequest;
            let sent = send(ws, "sysdig", &sysdig_env(), place, "RELEASE", prune);
            let held = sysdig.held();
            assert!(
                held.contains(&42),
                "{names:?} {removal:?}: {held:?} {sent:?}"
            );
        }
    }
}

/// The change's own copy deleted by hand (#4883): the lookup after it finds
/// production's 42 by its marker, to update or to disable, and the rule the
/// lost copy replaced is no more known to be production's than 42 is.
#[test]
fn a_sysdig_rule_found_for_a_lost_copy_keeps_productions() {
    for status in ["DEVELOPMENT", "DISABLED"] {
        let sysdig = Sysdig::new(true);
        let tip = sysdig_rule("Old", "PRODUCTION");
        let ws = workspace("sysdig", &sysdig.setup(), Some(&tip));
        let ws = ws.path();
        let send = |name: &str, status: &str| {
            write_rule(ws, &sysdig_rule(name, status));
            let place = Place::PullRequest;
            let strategy = if status == "DISABLED" {
                "RELEASE"
            } else {
                "PREVIEW"
            };
            let sent = send(ws, "sysdig", &sysdig_env(), place, strategy, false);
            assert_eq!(sent.result.exit, ExitCode::Success, "{status}: {sent:?}");
        };
        send("New", "DEVELOPMENT");
        send("Newer", "DEVELOPMENT");
        assert_eq!(sysdig.held(), [42, 43, 44], "{status}");
        sysdig.rules.lock().unwrap().remove(&44);
        send("Old", status);
        let bound = record(ws)["platforms"]["sysdig"]["lab"].clone();
        assert_eq!(bound["id"], "42", "{status}: {bound}");
        assert_eq!(bound.get("replaces"), None, "{status}: {bound}");
        send("New", "DEVELOPMENT");
        assert_eq!(sysdig.held(), [42, 43], "{status}: {:?}", sysdig.calls());
    }
}

/// A tuning found is the one the record lists, not one a marker names, so
/// the rule the block was before is still the one that may be production's.
#[test]
fn a_sysdig_tuning_taken_again_still_replaces_productions_rule() {
    let sysdig = Sysdig::new(true);
    let tip = sysdig_rule("Old", "PRODUCTION");
    let ws = workspace("sysdig", &sysdig.setup(), Some(&tip));
    let ws = ws.path();
    let tuning = |name: &str| {
        rule(
            name,
            "sysdig",
            "DEVELOPMENT",
            &format!("    append_to_rule: {name}\n    condition: and not container\n"),
        )
    };
    let blocks = [
        sysdig_rule("Old", "DEVELOPMENT"),
        tuning("Old"),
        tuning("Other"),
        tuning("Old"),
    ];
    for block in blocks {
        write_rule(ws, &block);
        let sent = sysdig.push(ws);
        assert_eq!(sent.result.exit, ExitCode::Success, "{sent:?}");
    }
    let bound = record(ws)["platforms"]["sysdig"]["lab"].clone();
    assert_eq!(bound["tuning"], true, "{bound}");
    assert_eq!(bound["replaces"], "42", "{bound}");
    assert!(sysdig.held().contains(&42));
}

/// What the tip cannot tell counts as production's: the branch is not
/// fetched, or a file that names the rule does not load. A broken file that
/// does not name it changes nothing.
#[test]
fn a_sysdig_rename_keeps_a_rule_the_tip_cannot_tell_from_productions() {
    let named = format!("name: [\n# {UUID}\n");
    for (broken, kept) in [
        (None, true),
        (Some(named.as_str()), true),
        (Some("name: [\n"), false),
    ] {
        let sysdig = Sysdig::new(false);
        let ws = workspace("sysdig", &sysdig.setup(), broken);
        if broken.is_none() {
            git(ws.path(), &["update-ref", "-d", "refs/remotes/origin/main"]);
        }
        for name in ["Old", "New"] {
            write_rule(ws.path(), &sysdig_rule(name, "DEVELOPMENT"));
            let sent = sysdig.push(ws.path());
            assert_eq!(sent.result.exit, ExitCode::Success, "{broken:?}: {sent:?}");
        }
        let held = sysdig.held();
        assert_eq!(held.len(), if kept { 2 } else { 1 }, "{broken:?}: {held:?}");
    }
}

/// A shard that binds production's rule to another id, which production's
/// tenant holds, says the pull request's copy is its own (#4678): through a
/// `PREVIEW` tenant of the same backend, the rename deletes the old copy.
#[test]
fn a_sysdig_rename_deletes_a_copy_the_shard_shows_is_not_productions() {
    for (bound, held) in [(false, vec![50, 51]), (true, vec![51])] {
        let sysdig = Sysdig::new(false);
        let tip = sysdig_rule("Old", "PRODUCTION");
        let ws = workspace("sysdig", &sysdig.setup(), Some(&tip));
        let config = ws
            .path()
            .join(".opentide/configurations/platforms/sysdig.toml");
        let text = std::fs::read_to_string(&config).unwrap();
        let text = text.replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]");
        std::fs::write(
            &config,
            format!(
                "{text}\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n\
                 [tenants.setup]\n{}",
                sysdig.setup()
            ),
        )
        .unwrap();
        write_rule(ws.path(), &sysdig_rule("Old", "DEVELOPMENT"));
        let sent = sysdig.push(ws.path());
        assert_eq!(sent.result.exit, ExitCode::Success, "{sent:?}");
        if bound {
            let shards = ws.path().join(".opentide/states/deployment");
            std::fs::create_dir_all(&shards).unwrap();
            std::fs::write(
                shards.join(format!("{UUID}.json")),
                format!(
                    "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sysdig\": \
                     {{\"production\": {{\"id\": \"42\", \"name\": \"Old\", \"policies\": \
                     [7]}}}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
                ),
            )
            .unwrap();
        }
        write_rule(ws.path(), &sysdig_rule("New", "DEVELOPMENT"));
        let sent = sysdig.push(ws.path());
        assert_eq!(sent.result.exit, ExitCode::Success, "{sent:?}");
        assert_eq!(sysdig.held(), held, "{bound}: {:?}", sysdig.calls());
    }
}

/// How a change removes its rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Removal {
    /// A status that deletes it.
    Status,
    /// Its file deleted, and `--prune`.
    Prune,
}

impl Removal {
    /// Writes the removal in *ws*; *text* is the rule's file at a status.
    fn write(self, ws: &Path, text: &dyn Fn(&str) -> String) {
        match self {
            Self::Status => write_rule(ws, &text("REMOVED")),
            // Committed: a file the commit still holds is not retired (#4729).
            // The target branch's tip stays where it is.
            Self::Prune => {
                std::fs::remove_file(ws.join("objects/rules/a.yaml")).unwrap();
                git(ws, &["add", "-A"]);
                git(ws, &["commit", "-q", "--allow-empty", "-m", "removed"]);
            }
        }
    }
}

/// A pull request that adopted production's rule while no shard binds it, and
/// then removes it, keeps it (#4763), and its dry run says so. The change's own
/// copy (the tip has the rule at a status promotion does not move, or not at
/// all) goes with it.
#[test]
fn a_sysdig_removal_keeps_productions_rule_while_its_shard_is_not_written() {
    for removal in [Removal::Status, Removal::Prune] {
        for (tip, promoted, productions) in [
            (Some("PRODUCTION"), true, true),
            (Some("STAGING"), true, true),
            (Some("STAGING"), false, false),
            (None, true, false),
        ] {
            let case = format!("{removal:?} {tip:?} {promoted}");
            let sysdig = Sysdig::new(productions);
            let old = tip.map(|status| sysdig_rule("Old", status));
            let ws = workspace("sysdig", &sysdig.setup(), old.as_deref());
            let ws = ws.path();
            if !promoted {
                promotion_off(ws);
                commit(ws);
            }
            write_rule(ws, &sysdig_rule("Old", "DEVELOPMENT"));
            sysdig.push(ws);
            let first = sysdig.held();
            assert_eq!(first == [42], productions, "{case}: {first:?}");
            let recorded = record(ws);

            removal.write(ws, &|status| sysdig_rule("Old", status));
            let prune = removal == Removal::Prune;
            let (kept, document) = dry_run(ws, "sysdig", &sysdig_env(), prune);
            assert_eq!(kept, productions, "{case}: {document}");
            let sent = send(
                ws,
                "sysdig",
                &sysdig_env(),
                Place::PullRequest,
                "RELEASE",
                prune,
            );
            assert_eq!(sent.result.exit, ExitCode::Success, "{case}: {sent:?}");
            let (status, reason) = outcome(&sent);
            if productions {
                assert_eq!(sysdig.held(), [42], "{case}: {:?}", sysdig.calls());
                assert_eq!(status, "skipped", "{case}");
                assert!(reason.contains("does not delete it"), "{case}: {reason}");
                assert_eq!(record(ws), recorded, "{case}");
            } else {
                assert_eq!(status, "deployed", "{case}: {reason}");
                assert_eq!(sysdig.held(), Vec::<i64>::new(), "{case}");
                assert_eq!(record(ws), Value::Null, "{case}");
            }
        }
    }
}

/// After a rename beside production's rule 42, `--prune` deletes the change's
/// own rule alone, as where the shard binds 42, and a `DELETION` status sends
/// nothing, as there too. The record then says only which policies the change
/// put 42 in, for production's next run (#4855).
#[test]
fn a_sysdig_removal_after_a_rename_keeps_productions_rule() {
    for removal in [Removal::Status, Removal::Prune] {
        let sysdig = Sysdig::new(true);
        let tip = sysdig_rule("Old", "PRODUCTION");
        let ws = workspace("sysdig", &sysdig.setup(), Some(&tip));
        let ws = ws.path();
        for name in ["Old", "New"] {
            write_rule(ws, &sysdig_rule(name, "DEVELOPMENT"));
            sysdig.push(ws);
        }
        assert_eq!(sysdig.held(), [42, 43], "{removal:?}");
        removal.write(ws, &|status| sysdig_rule("New", status));
        let prune = removal == Removal::Prune;
        let (kept, document) = dry_run(ws, "sysdig", &sysdig_env(), prune);
        assert_eq!(kept, !prune, "{removal:?}: {document}");
        assert_eq!(
            document.contains("leaves rule 42"),
            prune,
            "{removal:?}: {document}"
        );
        let place = Place::PullRequest;
        let sent = send(ws, "sysdig", &sysdig_env(), place, "RELEASE", prune);
        assert_eq!(sent.result.exit, ExitCode::Success, "{removal:?}: {sent:?}");
        let held = sysdig.held();
        let calls = sysdig.calls();
        assert_eq!(
            held,
            if prune { vec![42] } else { vec![42, 43] },
            "{removal:?}: {calls:?}"
        );
        let left = record(ws);
        assert_eq!(left["platforms"]["sysdig"].is_null(), prune, "{left}");
        let joined = &left["joined"]["sysdig"]["lab"];
        assert_eq!(joined.as_array().map(Vec::len), Some(1), "{left}");
        assert_eq!(joined[0]["id"], "42", "{left}");
    }
}

/// The tip's rules are read from the folder its own configuration names: a
/// pull request that moves the rules folder does not make production's rule
/// its own. A tip that has no such folder deploys no rule.
#[test]
fn the_tips_rules_are_read_where_its_own_configuration_says() {
    for (rules_at_tip, status) in [(true, "PRODUCTION"), (false, "")] {
        let sysdig = Sysdig::new(rules_at_tip);
        let tip = sysdig_rule("Old", status);
        let ws = workspace(
            "sysdig",
            &sysdig.setup(),
            rules_at_tip.then_some(tip.as_str()),
        );
        let ws = ws.path();
        if rules_at_tip {
            std::fs::rename(ws.join("objects/rules"), ws.join("detections")).unwrap();
            std::fs::create_dir_all(ws.join("objects/rules")).unwrap();
            std::fs::remove_file(ws.join("detections/a.yaml")).unwrap();
            std::fs::write(
                ws.join(".opentide/configurations/paths.toml"),
                "[paths.objects]\nrule = \"detections\"\n",
            )
            .unwrap();
        } else {
            std::fs::remove_file(ws.join("objects/rules/bystander.yaml")).unwrap();
            commit(ws);
        }
        let folder = if rules_at_tip {
            "detections"
        } else {
            "objects/rules"
        };
        for name in ["Old", "New"] {
            let text = sysdig_rule(name, "DEVELOPMENT");
            std::fs::write(ws.join(folder).join("a.yaml"), text).unwrap();
            let sent = sysdig.push(ws);
            assert_eq!(sent.result.exit, ExitCode::Success, "{folder}: {sent:?}");
        }
        // A tip with no rules folder deploys no rule: the change's own copy
        // goes with its rename.
        let left = if rules_at_tip { 2 } else { 1 };
        assert_eq!(sysdig.held().len(), left, "{folder}: {:?}", sysdig.calls());
    }
}

const CS_RULES: &str = "https://api.eu-1.crowdstrike.com/correlation-rules/entities/rules/v1";
const CS_LISTING: &str =
    "https://api.eu-1.crowdstrike.com/correlation-rules/queries/rules/v1?limit=100&offset=0";
const CS_SECRET: &str = "replayed-credential-value";
const CS_RULE: &str = "cs-rule-1";

/// What a CrowdStrike run is: the status of the tip's rule (`None`: not the
/// rule), whether `[promotion]` is on, what the change writes, and the run.
struct Falcon {
    tip: Option<&'static str>,
    promotion: bool,
    change: Change,
    place: Place,
}

/// What the change of a [`Falcon`] does.
#[derive(Clone, Copy, Debug)]
enum Change {
    /// The rule without its stop bound, `--strategy PREVIEW`.
    Unbounded,
    /// The rule removed, `--strategy RELEASE`.
    Removed(Removal),
}

/// The requests a push of the pull request sends whose block has no stop
/// bound. The tip has the rule at *status*; `None`: not the rule.
fn crowdstrike_calls(status: Option<&'static str>) -> Vec<String> {
    let calls = falcon(&Falcon {
        tip: status,
        promotion: true,
        change: Change::Unbounded,
        place: Place::PullRequest,
    });
    assert!(
        calls.contains(&format!("GET {CS_RULES}?ids={CS_RULE}")),
        "{calls:?}"
    );
    calls
}

/// The requests *run* sends while the tenant holds the recorded rule with a
/// stop bound. A removal's dry run says whether they delete it.
fn falcon(run: &Falcon) -> Vec<String> {
    let cassette =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/cassettes/crowdstrike/deploy.json");
    let mut cassette = Cassette::parse(&std::fs::read_to_string(cassette).unwrap()).unwrap();
    let mut read = cassette.interactions[4].clone();
    read.request.method = "GET".into();
    read.request.url = format!("{CS_RULES}?ids={CS_RULE}");
    read.response.body = Body::Text(
        json!({"meta": {}, "errors": [], "resources": [{"id": CS_RULE, "rule_id": CS_RULE,
            "name": "Rule", "description": format!("Rule.\nopentide: {UUID}"),
            "operation": {"schedule": {"definition": "@every 1h0m"},
                "start_on": "2025-04-15T19:00:00Z", "stop_on": "2027-01-01T10:00:00Z"}}]})
        .to_string(),
    );
    let delete = cassette.interactions[4].clone();
    let mut listing = read.clone();
    CS_LISTING.clone_into(&mut listing.request.url);
    listing.response.body = Body::Text(
        json!({"meta": {"pagination": {"offset": 0, "limit": 100, "total": 1}}, "errors": [],
            "resources": [CS_RULE]})
        .to_string(),
    );
    // A push reads no record: it finds the rule by its marker first.
    let found = match run.place {
        Place::PullRequest => Vec::new(),
        Place::Push(_) => vec![listing, read.clone()],
    };
    let token = cassette.interactions[0].clone();
    cassette.interactions = [vec![token], found, vec![read, delete]].concat();
    let proxy = Proxy::start(
        Mode::Replay { cassette },
        Redaction::new([CS_SECRET.to_owned()]),
    )
    .unwrap();
    let mut ca = tempfile::NamedTempFile::new().unwrap();
    ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
    let mut env = proxy.client_env(ca.path().to_str().unwrap());
    env.push(("CROWDSTRIKE_CLIENT_SECRET".to_owned(), CS_SECRET.to_owned()));
    let block = "    query: index=main\n    details:\n      trigger: verbose\n      outcome: \
                 detection\n    schedule:\n      frequency: 1h\n      lookback: 2h\n";
    let tip = (run.tip).map(|status| rule("Rule", "crowdstrike", status, block));
    let ws = workspace(
        "crowdstrike",
        "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\nclient_secret = \
         \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
        tip.as_deref(),
    );
    if !run.promotion {
        promotion_off(ws.path());
        commit(ws.path());
    }
    let (strategy, prune) = match run.change {
        Change::Unbounded => ("PREVIEW", false),
        Change::Removed(removal) => ("RELEASE", removal == Removal::Prune),
    };
    let text = |status: &str| rule("Rule", "crowdstrike", status, block);
    match run.change {
        Change::Unbounded => write_rule(ws.path(), &text("DEVELOPMENT")),
        Change::Removed(removal) => {
            write_rule(ws.path(), &text("DEVELOPMENT"));
            removal.write(ws.path(), &text);
        }
    }
    // What an earlier push of the change recorded: the rule it adopted.
    let dir = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(format!("{UUID}.json")),
        serde_json::to_string(&json!({
            "changes": {"crowdstrike": {"lab": [{"number": 41, "platform": "github",
                "recorded_at": "2026-12-21T10:15:00+00:00",
                "url": "https://github.com/o/r/pull/41", "version": 1}]}},
            "object_uuid": UUID, "platforms": {"crowdstrike": {"lab": CS_RULE}},
            "schema": "inflight.deployment::1.0"}))
        .unwrap(),
    )
    .unwrap();
    let planned = matches!(run.change, Change::Removed(_))
        .then(|| dry_run(ws.path(), "crowdstrike", &env, prune).0);
    let sent = send(ws.path(), "crowdstrike", &env, run.place, strategy, prune);
    let calls: Vec<String> = proxy
        .requests()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url))
        .collect();
    let deleted = calls.contains(&format!("DELETE {CS_RULES}?ids={CS_RULE}"));
    assert!(planned.is_none_or(|kept| kept != deleted), "{sent:?}");
    calls
}

/// A `DELETION` status and `--prune` keep production's CrowdStrike rule as
/// they keep its Sysdig rule (#4763), and delete the change's own.
#[test]
fn a_crowdstrike_removal_keeps_productions_rule_while_its_shard_is_not_written() {
    for removal in [Removal::Status, Removal::Prune] {
        for (tip, promotion, productions) in [
            (Some("PRODUCTION"), true, true),
            (Some("STAGING"), true, true),
            (Some("STAGING"), false, false),
            (None, true, false),
        ] {
            let calls = falcon(&Falcon {
                tip,
                promotion,
                change: Change::Removed(removal),
                place: Place::PullRequest,
            });
            let deletes = (calls.iter())
                .filter(|call| call.starts_with("DELETE"))
                .count();
            assert_eq!(
                deletes,
                usize::from(!productions),
                "{removal:?} {tip:?} {promotion}: {calls:?}"
            );
        }
    }
}

/// Removing a CrowdStrike stop bound takes a delete and a create: production's
/// rule is updated in place instead, and only a rule the tip does not have is
/// deleted.
#[test]
fn a_crowdstrike_stop_bound_keeps_productions_rule_while_its_shard_is_not_written() {
    let delete = format!("DELETE {CS_RULES}?ids={CS_RULE}");
    let update = format!("PATCH {CS_RULES}");
    for status in [Some("PRODUCTION"), Some("STAGING")] {
        let calls = crowdstrike_calls(status);
        assert!(!calls.contains(&delete), "{status:?}: {calls:?}");
        assert!(calls.contains(&update), "{status:?}: {calls:?}");
    }
    let calls = crowdstrike_calls(None);
    assert!(calls.contains(&delete), "{calls:?}");
}

/// A push without `RELEASE` names no target branch. On the default branch the
/// pushed commit says whether production deploys the rule; on another branch,
/// the default branch does. Where neither deploys it, the stop bound goes.
#[test]
fn a_push_without_release_reads_what_production_deploys_from_the_pushed_commit() {
    let delete = format!("DELETE {CS_RULES}?ids={CS_RULE}");
    for (tip, promotion, branch, kept) in [
        ("STAGING", true, "main", true),
        ("STAGING", false, "main", false),
        ("STAGING", false, "topic", false),
        ("PRODUCTION", false, "topic", true),
    ] {
        let calls = falcon(&Falcon {
            tip: Some(tip),
            promotion,
            change: Change::Unbounded,
            place: Place::Push(branch),
        });
        assert_eq!(
            !calls.contains(&delete),
            kept,
            "{tip} {promotion} {branch}: {calls:?}"
        );
    }
}

/// A Kibana space holding one rule by its `rule_id`, of a type.
struct Kibana {
    rt: tokio::runtime::Runtime,
    server: MockServer,
    rule: Arc<Mutex<Option<Value>>>,
}

impl Kibana {
    /// Holding the rule as a `query` rule.
    fn new() -> Self {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(MockServer::start());
        let rule = Arc::new(Mutex::new(Some(json!({"id": "kb-1", "rule_id": UUID,
            "type": "query", "name": "Rule", "tags": ["opentide"], "immutable": false}))));
        let held = Arc::clone(&rule);
        rt.block_on(
            Mock::given(wiremock::matchers::any())
                .respond_with(move |request: &Request| {
                    let mut held = held.lock().unwrap();
                    if !request.url.path().ends_with("/api/detection_engine/rules") {
                        return ResponseTemplate::new(200).set_body_json(json!({}));
                    }
                    let answer = match (request.method.as_str(), held.as_ref()) {
                        ("POST" | "PUT", _) => {
                            let sent = serde_json::from_slice(&request.body).unwrap();
                            held.insert(sent).clone()
                        }
                        ("DELETE", Some(_)) => held.take().unwrap(),
                        ("GET", Some(rule)) => rule.clone(),
                        _ => {
                            let message = format!("rule_id: \"{UUID}\" not found");
                            return ResponseTemplate::new(404)
                                .set_body_json(json!({"message": message, "status_code": 404}));
                        }
                    };
                    ResponseTemplate::new(200).set_body_json(answer)
                })
                .mount(&server),
        );
        Self { rt, server, rule }
    }

    fn setup(&self) -> String {
        let uri = self.server.uri();
        format!(
            "url = \"{uri}\"\nelasticsearch_url = \"{uri}\"\napi_key = \"$ELASTIC_API_KEY\"\n\
             space = \"soc\"\nindex = [\"logs-*\"]\n"
        )
    }

    /// The type of the rule it holds.
    fn held(&self) -> Option<String> {
        let held = self.rule.lock().unwrap();
        held.as_ref()
            .map(|rule| rule["type"].as_str().unwrap().to_owned())
    }

    /// The writes it saw.
    fn writes(&self) -> Vec<String> {
        let seen = self.rt.block_on(self.server.received_requests()).unwrap();
        seen.iter()
            .filter(|request| request.url.path().ends_with("/api/detection_engine/rules"))
            .map(|request| request.method.to_string())
            .filter(|method| method != "GET")
            .collect()
    }
}

/// The rule as an Elastic rule of *kind* in *status*.
fn elastic_rule(kind: &str, status: &str) -> String {
    let query = match kind {
        "eql" => "    query: 'process where process.name == \"a.exe\"'\n",
        _ => "    language: kuery\n    query: 'process.name: \"a.exe\"'\n",
    };
    let block = format!(
        "    type: {kind}\n{query}    scheduling:\n      interval: 5m\n      lookback: 1m\n"
    );
    rule("Rule", "elastic", status, &block)
}

fn elastic_env() -> Vec<(String, String)> {
    vec![("ELASTIC_API_KEY".to_owned(), "key".to_owned())]
}

/// Kibana changes a rule's type only when the rule is deleted and created
/// again. In a pull request that is a delete of production's rule wherever
/// production deploys it, or may, so nothing is sent; a rule of the change's
/// own is replaced. The push after the merge replaces production's.
#[test]
fn a_pull_request_changing_an_elastic_rules_type_keeps_productions_rule() {
    // At the tip: production's, production's once promoted, a file that names
    // the rule and does not load, the rule removed, and no rule.
    let broken = format!("name: [\n# {UUID}\n");
    for (tip, kept) in [
        (Some(elastic_rule("query", "PRODUCTION")), true),
        (Some(elastic_rule("query", "STAGING")), true),
        (Some(broken), true),
        (Some(elastic_rule("query", "REMOVED")), false),
        (None, false),
    ] {
        let kibana = Kibana::new();
        let ws = workspace("elastic", &kibana.setup(), tip.as_deref());
        write_rule(ws.path(), &elastic_rule("eql", "STAGING"));
        let sent = push(ws.path(), "elastic", &elastic_env());
        let (status, reason) = outcome(&sent);
        let case = format!("{tip:?}: {sent:?}");
        if kept {
            assert_eq!(kibana.writes(), Vec::<String>::new(), "{case}");
            assert_eq!(kibana.held().as_deref(), Some("query"), "{case}");
            assert_eq!(status, "skipped", "{case}");
            assert!(reason.contains("persist state"), "{case}");
            assert!(reason.contains("type change"), "{case}");
            assert!(reason.contains("held until the merge"), "{case}");
            assert_eq!(record(ws.path()), Value::Null, "{case}");
            write_rule(ws.path(), &elastic_rule("eql", "PRODUCTION"));
            commit(ws.path());
            let place = Place::Push("main");
            let sent = send(
                ws.path(),
                "elastic",
                &elastic_env(),
                place,
                "RELEASE",
                false,
            );
            assert_eq!(outcome(&sent).0, "deployed", "{case}\n{sent:?}");
        }
        assert_eq!(kibana.writes(), ["DELETE", "POST"], "{case}");
        assert_eq!(kibana.held().as_deref(), Some("eql"), "{case}");
    }
}
