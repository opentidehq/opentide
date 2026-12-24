//! `opentide deploy` from a pull request while production's write-back is
//! missing, end to end (#4597): production created the rule on a tenant that
//! takes both `PREVIEW` and `RELEASE`, and no shard says so. A pull request
//! finds production's rule by its marker and records it. It may update that
//! rule in place; it never deletes it to replace it (a Sysdig rename). What the target branch deploys there
//! tells it whose the rule is. Every answer of the tenants is synthetic.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::{Args, Context, Lines, Sent, run};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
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
    if let Some(tip) = tip {
        write_rule(ws, tip);
    }
    git(ws, &["init", "-q", "-b", "main"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "tip"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    dir
}

/// A push of pull request 41 to `main`: `--strategy PREVIEW --all`.
fn push(ws: &Path, platform: &str, env: &[(String, String)]) -> Sent {
    let events = tempfile::tempdir().unwrap();
    let event = events.path().join("event.json");
    std::fs::write(
        &event,
        "{\"pull_request\": {\"number\": 41, \"html_url\": \"https://github.com/o/r/pull/41\"}}",
    )
    .unwrap();
    let env = Env::from_pairs(
        [
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
            ("GITHUB_BASE_REF", "main"),
            ("GITHUB_EVENT_PATH", event.to_str().unwrap()),
        ]
        .into_iter()
        .map(|(name, value)| (name.to_owned(), value.to_owned()))
        .chain(env.iter().cloned()),
    );
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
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
        push(
            ws,
            "sysdig",
            &[("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())],
        )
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
