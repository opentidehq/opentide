//! What `deploy` decides when one rule or one tenant cannot go: the rule or
//! the tenant says why, and the rest of the run still goes. Walked over the
//! platforms through the command line, each against the vendor in memory of
//! `crates/testdata/vendors`, installed as the run's transport. A test binary
//! of its own: the transport is the process's while installed.

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "../../testdata/vendors/mod.rs"]
#[allow(dead_code, reason = "each test binary uses some of the vendors")]
mod vendors;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use opentide_cli::commands::deploy_send::{self, Lines};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
use opentide_cli::redact::Redactor;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::BoxFuture;
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, SetupError, StatusCode, Transport, TransportFactory,
    TransportFailure, TransportSpec,
};
use opentide_connectors::{Registry, builtin};
use serde_json::json;
use tokio_util::sync::CancellationToken;
use vendors::{Asked, Reply, Vendor};

/// What a test does to a request before the vendor sees it: an answer of
/// its own, or `None` for the vendor's.
type Hook = Box<dyn FnMut(&str, &Asked) -> Option<Reply> + Send>;

#[derive(Default)]
struct Held {
    hosts: BTreeMap<String, Box<dyn Vendor>>,
    hook: Option<Hook>,
    /// Every request but a sign-in, as `host METHOD path`.
    sent: Vec<(String, Asked)>,
}

/// The network of a test: the tenants by their host.
#[derive(Clone, Default)]
struct Net(Arc<Mutex<Held>>);

impl std::fmt::Debug for Net {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Net")
    }
}

fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Net {
    fn answer(&self, request: &Request) -> Reply {
        let url = request.url();
        let host = url.host_str().unwrap_or_default().to_owned();
        if host == METADATA {
            let asked = Asked {
                method: request.method().to_string(),
                path: url.path().to_owned(),
                query: Vec::new(),
                body: String::new(),
            };
            locked(&self.0).sent.push((host, asked));
            let token = json!({"access_token": "a-token", "token_type": "Bearer",
                "expires_in": 3600});
            return Reply::json(200, &token);
        }
        let asked = Asked {
            method: request.method().to_string(),
            path: url.path().to_owned(),
            query: url.query_pairs().into_owned().collect(),
            body: String::from_utf8_lossy(request.body().unwrap_or_default()).into_owned(),
        };
        let mut held = locked(&self.0);
        held.sent.push((host.clone(), asked.clone()));
        if let Some(reply) = held.hook.as_mut().and_then(|hook| hook(&host, &asked)) {
            return reply;
        }
        let tenant = held.hosts.get_mut(&host).expect("a configured tenant");
        tenant.answer(&asked)
    }

    /// The names of the rules the tenant at *host* holds.
    fn names(&self, host: &str) -> Vec<String> {
        let held = locked(&self.0);
        let rules = held.hosts[host].rules();
        let mut names: Vec<String> = rules.into_iter().map(|rule| rule.name).collect();
        names.sort();
        names
    }

    /// The requests that reached the tenant at *host*.
    fn requests(&self, host: &str) -> Vec<String> {
        let held = locked(&self.0);
        let to = held.sent.iter().filter(|(to, _)| to == host);
        to.map(|(_, asked)| asked.to_string()).collect()
    }

    /// A person deletes the rule named *name* at the tenant's console.
    fn person_deletes(&self, host: &str, name: &str) {
        let mut held = locked(&self.0);
        let tenant = held.hosts.get_mut(host).expect("a configured tenant");
        let rules = tenant.rules();
        let rule = rules.iter().find(|rule| rule.name == name).unwrap();
        tenant.person_deletes(&rule.id);
    }

    fn hook(&self, hook: impl FnMut(&str, &Asked) -> Option<Reply> + Send + 'static) {
        locked(&self.0).hook = Some(Box::new(hook));
    }
}

impl Transport for Net {
    fn execute<'a>(
        &'a self,
        request: Request,
        _: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let reply = self.answer(&request);
        Box::pin(async move {
            let mut headers = HeaderMap::new();
            headers.insert("content-type", "application/json".parse().unwrap());
            headers.insert("retry-after", "0".parse().unwrap());
            if request.url().host_str() == Some("metadata.google.internal") {
                headers.insert("metadata-flavor", "Google".parse().unwrap());
            }
            Ok(Response::new(
                StatusCode::from_u16(reply.status).unwrap(),
                headers,
                request.url().clone(),
                (Duration::ZERO, Duration::ZERO),
                Ok(reply.body.into_bytes()),
            ))
        })
    }
}

impl TransportFactory for Net {
    fn make(&self, _: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, SetupError> {
        Ok(Arc::new(self.clone()))
    }
}

/// One installed stand-in at a time: the transport is the process's.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

/// What a test needs to know of a platform.
#[derive(Clone, Copy)]
struct Platform {
    id: &'static str,
    /// `[tenants.setup]` of a tenant at this host.
    setup: fn(&str) -> String,
    /// The members of a rule's block after its `status`, running tool *n*.
    block: fn(u8) -> String,
    /// A block that does not compile.
    broken: &'static str,
    /// An empty tenant.
    empty: fn() -> Box<dyn Vendor>,
    /// The name a tenant holds rule *n* under.
    held: fn(u8) -> String,
}

fn title(n: u8) -> String {
    format!("Rule {n}")
}

const BITDEFENDER: Platform = Platform {
    id: "bitdefender",
    setup: |host| {
        format!("ssl = true\nurl = \"https://{host}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n")
    },
    block: |n| {
        format!(
            "    schema: platform::bitdefender::1.0\n    detection:\n      target: process\n      \
             criteria:\n      - field: Process.CommandLine\n        contains: 'tool{n}.exe'\n"
        )
    },
    broken: "    schema: platform::bitdefender::1.0\n",
    empty: || Box::<vendors::bitdefender::Bitdefender>::default(),
    held: title,
};

const DATADOG: Platform = Platform {
    id: "datadog",
    setup: |host| {
        format!(
            "api_url = \"https://{host}\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n"
        )
    },
    block: |n| {
        format!(
            "    queries:\n    - name: a\n      query: 'source:okta @process.name:tool{n}.exe'\n    \
             detection:\n      method: threshold\n      window: 5m\n    cases:\n    - condition: \
             a > 0\n"
        )
    },
    broken: "    cases:\n    - condition: a > 0\n",
    empty: || Box::<vendors::datadog::Datadog>::default(),
    held: title,
};

const EXABEAM: Platform = Platform {
    id: "exabeam",
    setup: |host| {
        format!(
            "ssl = true\nregion = \"eu\"\napi_url = \"https://{host}\"\nclient_id = \
             \"$EXABEAM_CLIENT_ID\"\nclient_secret = \"$EXABEAM_CLIENT_SECRET\"\n"
        )
    },
    block: |n| {
        format!(
            "    schema: platform::exabeam::1.0\n    sequences:\n      - query: \
             'user:\"tool-{n}\"'\n"
        )
    },
    broken: "    schema: platform::exabeam::1.0\n",
    empty: || Box::<vendors::exabeam::Exabeam>::default(),
    held: title,
};

const GOOGLE_SECOPS: Platform = Platform {
    id: "google_secops",
    setup: |host| {
        format!(
            "ssl = true\nendpoint = \"https://{host}\"\nproject = \"acme\"\nlocation = \
             \"eu\"\ninstance = \"{}\"\ndeletion = \"delete\"\n",
            host.trim_end_matches(".invalid")
        )
    },
    block: |n| {
        format!(
            "    events: |\n      $e.principal.process.file.full_path = \"tool{n}.exe\"\n    \
             condition: |\n      $e\n"
        )
    },
    broken: "    condition: |\n      $e\n",
    empty: || Box::<vendors::google_secops::GoogleSecops>::default(),
    held: |n| format!("rule_{n}"),
};

const GRAYLOG: Platform = Platform {
    id: "graylog",
    setup: |host| {
        format!("ssl = true\nurl = \"https://{host}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = []\n")
    },
    block: |n| {
        format!(
            "    query: process_name:tool{n}.exe\n    schedule:\n      window: 5m\n      every: 5m\n"
        )
    },
    broken: "    schedule:\n      window: 5m\n      every: 5m\n",
    empty: || Box::<vendors::graylog::Graylog>::default(),
    held: title,
};

const ELASTIC: Platform = Platform {
    id: "elastic",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\nelasticsearch_url = \"https://{host}\"\n\
             api_key = \"$ELASTIC_API_KEY\"\nspace = \"soc\"\nindex = [\"logs-*\"]\n"
        )
    },
    block: |n| {
        format!(
            "    schema: platform::elastic::1.0\n    type: query\n    language: kuery\n    \
             query: 'process.name: \"tool-{n}.exe\"'\n    scheduling:\n      interval: 5m\n      \
             lookback: 1m\n"
        )
    },
    broken: "    schema: platform::elastic::1.0\n    type: query\n    language: kuery\n    query: '*'\n    \
             suppression:\n      duration: 5m\n",
    empty: || Box::<vendors::elastic::Elastic>::default(),
    held: title,
};

const CARBON_BLACK: Platform = Platform {
    id: "carbon_black_cloud",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\norg_key = \"ORGKEY01\"\ntoken = \
             \"$CBC_TOKEN\"\nwatchlist = \"opentide\"\n"
        )
    },
    block: |n| format!("    query: process_name:tool{n}.exe\n"),
    broken: "",
    empty: || Box::<vendors::carbon_black::CarbonBlack>::default(),
    held: title,
};

const HARFANGLAB: Platform = Platform {
    id: "harfanglab",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
             sigma_source_id = \"src-sigma\"\nyara_source_id = \"src-yara\"\n"
        )
    },
    block: |n| {
        format!(
            "    schema: platform::harfanglab::1.0\n    yara:\n      meta:\n        \
             context: [file]\n        os: Windows\n      strings: |\n        \
             $a = \"tool{n}.exe\" ascii\n      condition: |\n        $a\n"
        )
    },
    broken: "",
    empty: || Box::<vendors::harfanglab::Harfanglab>::default(),
    held: title,
};

/// Every variable a setup names.
const SECRETS: &[(&str, &str)] = &[
    ("GRAVITYZONE_API_KEY", "key"),
    ("DD_API_KEY", "key"),
    ("DD_APP_KEY", "key"),
    ("EXABEAM_CLIENT_ID", "id"),
    ("EXABEAM_CLIENT_SECRET", "secret"),
    ("GRAYLOG_TOKEN", "token"),
    ("ELASTIC_API_KEY", "key"),
    ("CBC_TOKEN", "token"),
    ("HARFANGLAB_API_TOKEN", "token"),
];

fn uuid(n: u8) -> String {
    format!("00000000-0000-4000-80aa-0000000000{n:02}")
}

/// The file of rule *n* of *platform*, whose block is *block* after `status`.
fn rule(platform: &str, n: u8, status: &str, block: &str) -> String {
    format!(
        "name: {}\nmetadata:\n  uuid: {}\n  schema: rule::1.0\n  version: 1\n  created: \
         2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Finds a \
         process.\nresponse:\n  alert_severity: High\nconfigurations:\n  {platform}:\n    \
         status: {status}\n{block}",
        title(n),
        uuid(n),
    )
}

fn write(root: &Path, relative: &str, text: &str) {
    let path = root.join(relative);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// A workspace of *platform* with these tenants, each at `<name>.invalid`,
/// and a network on which each is empty.
fn workspace(platform: Platform, tenants: &[&str]) -> (tempfile::TempDir, Net) {
    let dir = tempfile::tempdir().unwrap();
    let net = Net::default();
    let mut toml = "[platform]\nenabled = true\n".to_owned();
    for name in tenants {
        let host = format!("{name}.invalid");
        toml.push_str(&format!(
            "\n[[tenants]]\nname = \"{name}\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
             [tenants.setup]\n{}",
            (platform.setup)(&host)
        ));
        locked(&net.0).hosts.insert(host, (platform.empty)());
    }
    let file = format!(".opentide/configurations/platforms/{}.toml", platform.id);
    write(dir.path(), &file, &toml);
    (dir, net)
}

/// Rules 1, 2, … of *platform*, all `PRODUCTION`, each with a block that
/// compiles.
fn rules(ws: &Path, platform: Platform, numbers: &[u8]) {
    for &n in numbers {
        let text = rule(platform.id, n, "PRODUCTION", &(platform.block)(n));
        write(ws, &format!("objects/rules/rule-{n}.yaml"), &text);
    }
}

/// What a run came to.
struct Run {
    code: i32,
    /// Whether the document says that some rules reported warnings.
    warned: bool,
    /// Each rule's row, as `tenant n status message`, in the run's order.
    rows: Vec<String>,
    /// The log, as a person reads it.
    log: String,
}

impl Run {
    /// The log's events named *name*, each as its JSON object.
    fn events(&self, name: &str) -> Vec<serde_json::Value> {
        let lines = self.log.lines();
        lines
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter(|event| event["event"] == name)
            .collect()
    }

    /// The one row of rule *n* on *tenant*, after the two names.
    fn row(&self, tenant: &str, n: u8) -> &str {
        let start = format!("{tenant} {n} ");
        let of: Vec<&str> = self
            .rows
            .iter()
            .filter_map(|row| row.strip_prefix(&start))
            .collect();
        match of.as_slice() {
            [row] => row,
            _ => panic!(
                "not one row for {tenant} {n} in {:?}\n{}",
                self.rows, self.log
            ),
        }
    }
}

/// `opentide --json deploy --platform <platform> --all` with both strategies.
fn deploy(ws: &Path, net: &Net, platform: &str) -> Run {
    let both = ["--strategy", "PREVIEW", "--strategy", "RELEASE"];
    deploy_as(ws, net, platform, &[], &both)
}

/// A pull request's CI run, on the target branch `main`.
const PULL_REQUEST: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "pull_request"),
    ("GITHUB_BASE_REF", "main"),
];

/// [`deploy`] with the variables *env* and the arguments *strategies*.
fn deploy_as(
    ws: &Path,
    net: &Net,
    platform: &str,
    env: &[(&str, &str)],
    strategies: &[&str],
) -> Run {
    let _one = locked(&ONE_AT_A_TIME);
    let _installed = transport::install(Arc::new(net.clone()));
    let mut argv = vec!["--json", "deploy", "--platform", platform, "--all"];
    argv.extend(strategies);
    let ran = cli::Cli::at(ws).home().envs(SECRETS).envs(env).run(&argv);
    let document = ran.json();
    let rows = document["results"]
        .as_array()
        .unwrap_or_else(|| panic!("{}\n{}", ran.stdout, ran.stderr));
    let rows = rows
        .iter()
        .map(|row| {
            let text = |key: &str| row[key].as_str().unwrap_or("").to_owned();
            let id = text("id");
            let n: u8 = id.rsplit_once("-0000000000").unwrap().1.parse().unwrap();
            let why = text("error") + &text("reason");
            format!("{} {n} {} {why}", text("tenant"), text("status"))
        })
        .collect();
    Run {
        code: ran.code,
        warned: document["warnings"]
            .to_string()
            .contains("deployment warnings"),
        rows,
        log: ran.stderr,
    }
}

/// One test a platform, so each says on its own what it found.
macro_rules! walked {
    ($check:ident: $($name:ident => $value:expr),+ $(,)?) => {
        mod $check {
            use super::*;
            $(
                #[test]
                fn $name() {
                    super::$check($value);
                }
            )+
        }
    };
}

/// Google SecOps' sign-in is the metadata server's: nothing names it in a
/// setup, so it is left out of what a tenant was sent.
const METADATA: &str = "metadata.google.internal";

/// *platform*'s broken block fails its rule with *message*, and the other
/// rule deploys. *logged* is the error its `compile_failed` event holds
/// (Exabeam and Elastic say it on the row alone).
fn a_rule_that_does_not_compile_fails_alone(
    (platform, message, logged): (Platform, &str, Option<&str>),
) {
    let id = platform.id;
    let (ws, net) = workspace(platform, &["eu"]);
    rules(ws.path(), platform, &[2]);
    let broken = rule(id, 1, "PRODUCTION", platform.broken);
    write(ws.path(), "objects/rules/rule-1.yaml", &broken);
    let run = deploy(ws.path(), &net, id);
    assert_eq!(run.code, 1, "{id}: {}", run.log);
    let failed = run.row("eu", 1);
    assert!(failed.starts_with("failed "), "{id}: {failed}");
    assert!(failed.contains(message), "{id}: {failed}");
    assert_eq!(run.row("eu", 2), "deployed ", "{id}");
    assert_eq!(net.names("eu.invalid"), [(platform.held)(2)], "{id}");
    if let Some(logged) = logged {
        let events = run.events("compile_failed");
        let [event] = events.as_slice() else {
            panic!("{id}: {}", run.log);
        };
        assert_eq!(
            event["code"],
            if id == GOOGLE_SECOPS.id {
                serde_json::Value::Null
            } else {
                "compile_failed".into()
            },
            "{id}"
        );
        assert_eq!(event["uuid"], uuid(1), "{id}");
        assert_eq!(event["tenant"], "eu", "{id}");
        assert_eq!(event["name"], "Rule 1", "{id}");
        assert!(
            event["error"].as_str().unwrap().contains(logged),
            "{id}: {event}"
        );
    }
}

walked!(a_rule_that_does_not_compile_fails_alone:
    bitdefender => (
        BITDEFENDER,
        "compile_failed: Bitdefender GravityZone cannot compile this rule: Rule \
         00000000-0000-4000-80aa-000000000001 has neither detection nor yara",
        Some("has neither detection nor yara"),
    ),
    datadog => (
        DATADOG,
        "compile_failed: Rule 00000000-0000-4000-80aa-000000000001 (Rule 1): Datadog Cloud \
         SIEM cannot compile this rule: configurations.datadog.queries: missing required field",
        Some("configurations.datadog.queries: missing required field"),
    ),
    exabeam => (
        EXABEAM,
        "Rule 00000000-0000-4000-80aa-000000000001 (Rule 1): Exabeam New-Scale SIEM cannot \
         compile this rule: configurations.exabeam.sequences: missing required field",
        None,
    ),
    google_secops => (
        GOOGLE_SECOPS,
        "compile_failed: Google SecOps cannot compile this rule: rule \"Rule 1\": \
         configurations.google_secops has no events",
        Some("configurations.google_secops has no events"),
    ),
    graylog => (
        GRAYLOG,
        "Graylog cannot compile this rule: configurations.graylog.query: missing required field",
        Some("configurations.graylog.query: missing required field"),
    ),
    elastic => (
        ELASTIC,
        "Rule 00000000-0000-4000-80aa-000000000001 (Rule 1): \
         configurations.elastic.suppression.group_by is missing",
        None,
    ),
);

fn a_lost_rule_is_not_created_again_while_git_ignores_its_state(platform: Platform) {
    let id = platform.id;
    let (ws, net) = workspace(platform, &["eu"]);
    rules(ws.path(), platform, &[1, 2]);
    let first = deploy(ws.path(), &net, id);
    assert_eq!(first.code, 0, "{id}: {}", first.log);
    // A person deletes rule 1 in the console, and git no longer sees the
    // shards: nobody would commit the id of a rule made again.
    net.person_deletes("eu.invalid", &(platform.held)(1));
    isolate::git(ws.path(), &["init", "-q"]);
    write(ws.path(), ".gitignore", ".opentide/states/deployment/\n");
    let run = deploy(ws.path(), &net, id);
    assert_eq!(run.code, 1, "{id}: {}", run.log);
    let refused = run.row("eu", 1);
    assert!(refused.starts_with("failed "), "{id}: {refused}");
    assert!(
        refused.contains("git ignores .opentide/states/deployment/"),
        "{id}: {refused}"
    );
    assert!(
        !run.row("eu", 2).starts_with("failed"),
        "{id}: {:?}",
        run.rows
    );
    assert_eq!(net.names("eu.invalid"), [(platform.held)(2)], "{id}");
}

walked!(a_lost_rule_is_not_created_again_while_git_ignores_its_state:
    bitdefender => BITDEFENDER,
    datadog => DATADOG,
    exabeam => EXABEAM,
    google_secops => GOOGLE_SECOPS,
    graylog => GRAYLOG,
    harfanglab => HARFANGLAB,
);

fn a_tenant_no_connection_can_be_made_to_fails_alone(platform: Platform) {
    let id = platform.id;
    let (ws, net) = workspace(platform, &["aa", "bb"]);
    rules(ws.path(), platform, &[1]);
    let file = ws
        .path()
        .join(format!(".opentide/configurations/platforms/{id}.toml"));
    let toml = std::fs::read_to_string(&file).unwrap();
    // The first tenant's `ssl` is no word for on or off.
    let at = toml.find("[tenants.setup]\n").unwrap() + "[tenants.setup]\n".len();
    let (head, tail) = toml.split_at(at);
    let tail = tail.replacen("ssl = true\n", "", 1);
    std::fs::write(&file, format!("{head}ssl = \"maybe\"\n{tail}")).unwrap();
    let run = deploy(ws.path(), &net, id);
    assert_eq!(run.code, 1, "{id}: {}", run.log);
    let failed = run.row("aa", 1);
    assert!(
        failed.starts_with("not_attempted not attempted: tenant aa failed"),
        "{id}: {failed}"
    );
    assert_eq!(run.row("bb", 1), "deployed ", "{id}: {}", run.log);
    assert!(net.requests("aa.invalid").is_empty(), "{id}");
    assert!(run.log.contains("maybe"), "{id}: {}", run.log);
}

walked!(a_tenant_no_connection_can_be_made_to_fails_alone:
    bitdefender => BITDEFENDER,
    datadog => DATADOG,
    exabeam => EXABEAM,
    google_secops => GOOGLE_SECOPS,
    graylog => GRAYLOG,
    elastic => ELASTIC,
);

// Elastic keeps no ids, so a record that does not read refuses nothing there.
fn a_tenant_with_no_rule_left_to_send_is_not_connected_to(platform: Platform) {
    let id = platform.id;
    let (ws, net) = workspace(platform, &["eu"]);
    rules(ws.path(), platform, &[1]);
    // A connection would fail on this `ssl`, and say so.
    let file = ws
        .path()
        .join(format!(".opentide/configurations/platforms/{id}.toml"));
    let toml = std::fs::read_to_string(&file).unwrap();
    let toml = toml.replacen("ssl = true\n", "", 1) + "ssl = \"maybe\"\n";
    std::fs::write(&file, toml).unwrap();
    let shard = format!(".opentide/states/deployment/{}.json", uuid(1));
    write(ws.path(), &shard, "{\n");
    let run = deploy(ws.path(), &net, id);
    assert_eq!(run.code, 1, "{id}: {}", run.log);
    let refused = run.row("eu", 1);
    assert!(refused.starts_with("failed "), "{id}: {refused}");
    assert!(refused.contains(&uuid(1)), "{id}: {refused}");
    assert!(!run.log.contains("maybe"), "{id}: {}", run.log);
    assert!(net.requests("eu.invalid").is_empty(), "{id}");
    assert!(net.requests(METADATA).is_empty(), "{id}");
}

walked!(a_tenant_with_no_rule_left_to_send_is_not_connected_to:
    bitdefender => BITDEFENDER,
    datadog => DATADOG,
    exabeam => EXABEAM,
    google_secops => GOOGLE_SECOPS,
    graylog => GRAYLOG,
);

/// Puts `.opentide/configurations/platforms/<id>.toml` through *edit*.
fn configure(ws: &Path, id: &str, edit: impl Fn(String) -> String) {
    let file = ws.join(format!(".opentide/configurations/platforms/{id}.toml"));
    let toml = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, edit(toml)).unwrap();
}

#[test]
fn a_datadog_rule_naming_a_rule_whose_record_does_not_read_fails_with_the_state_code() {
    let (ws, net) = workspace(DATADOG, &["eu"]);
    rules(ws.path(), DATADOG, &[2]);
    // Rule 2 is deployed first, so it has an id to update under.
    write(
        ws.path(),
        "objects/rules/rule-2.yaml",
        &rule("datadog", 2, "STAGING", &(DATADOG.block)(2)),
    );
    let preview = ["--strategy", "PREVIEW"];
    let first = deploy_as(ws.path(), &net, "datadog", PULL_REQUEST, &preview);
    assert_eq!(first.row("eu", 2), "deployed ", "{}", first.log);
    // Rule 1 counts the signals of rule 3, whose record does not read.
    let naming = format!(
        "    queries:\n    - name: a\n      from: signals\n      rules: [\"{}\"]\n    \
         detection:\n      method: threshold\n      window: 5m\n    cases:\n    - \
         condition: a > 0\n",
        uuid(3)
    );
    let naming = rule("datadog", 1, "STAGING", &naming);
    write(ws.path(), "objects/rules/rule-1.yaml", &naming);
    write(
        ws.path(),
        &format!(".opentide/states/deployment/{}.json", uuid(3)),
        "{\n",
    );
    // A pull request's run, which reads the records of the rules named.
    let run = deploy_as(ws.path(), &net, "datadog", PULL_REQUEST, &preview);
    assert_eq!(run.code, 1, "{}", run.log);
    let failed = run.row("eu", 1);
    assert!(failed.starts_with("failed deployment_state_"), "{failed}");
    assert!(failed.contains(&uuid(3)), "{failed}");
    let other = run.row("eu", 2);
    assert!(!other.starts_with("failed"), "{other}");
    assert_eq!(net.names("eu.invalid").len(), 1);
    let code = failed.split(' ').nth(1).unwrap().trim_end_matches(':');
    let events = run.events(code);
    let [event] = events.as_slice() else {
        panic!("{}", run.log);
    };
    assert_eq!(event["code"], code);
    assert_eq!(event["uuid"], uuid(1));
    assert_eq!(event["tenant"], "eu");
    assert_eq!(event["name"], "Rule 1");
    assert!(
        event["error"].as_str().unwrap().contains(&uuid(3)),
        "{event}"
    );
}

/// `deploy --platform <platform> --all --strategy RELEASE` called as a
/// library, with the variables *env*, stopped when *interrupted* says so.
fn library_run(
    ws: &Path,
    platform: &str,
    env: &[(&str, &str)],
    registry: &Registry,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> deploy_send::Sent {
    library_run_of(ws, platform, env, registry, interrupted, false)
}

/// [`library_run`] that retires definitions when *retire* says so.
fn library_run_of(
    ws: &Path,
    platform: &str,
    env: &[(&str, &str)],
    registry: &Registry,
    interrupted: &(dyn Fn() -> bool + Sync),
    retire: bool,
) -> deploy_send::Sent {
    let env = Env::from_pairs(
        env.iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
    );
    let args = deploy_send::Args {
        strategies: vec!["RELEASE".into()],
        all: true,
        platform: Some(platform.to_owned()),
        retire_definitions: retire,
        ..deploy_send::Args::default()
    };
    deploy_send::run(
        &args,
        &deploy_send::Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted,
            now: jiff::Timestamp::from_second(1_800_000_000).unwrap(),
            registry,
            lines: Lines {
                sink: Arc::new(Mutex::new(Vec::new())),
                console: Console {
                    colour: Colour::None,
                    width: None,
                },
                silent: true,
                quiet: false,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        },
    )
}

#[test]
fn a_graylog_tenant_whose_version_cannot_be_asked_for_fails_with_nothing_sent() {
    let (ws, net) = workspace(GRAYLOG, &["eu"]);
    rules(ws.path(), GRAYLOG, &[1]);
    let _one = locked(&ONE_AT_A_TIME);
    let _installed = transport::install(Arc::new(net.clone()));
    // A host that deploys from the network runtime's own thread: the run is
    // refused the runtime there, which is how the version read fails without
    // the server having been asked.
    let log = cli::Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(log.clone()));
    let config = Config {
        debug: false,
        quiet: false,
        json_lines: true,
        colour: Colour::None,
    };
    let redactor = Redactor::new(Vec::new(), Vec::new());
    let layer = LogLayer::new(config, sink, redactor, || "12:00:00".to_owned());
    let run = || {
        opentide_connectors::runtime::block_on(async {
            library_run(ws.path(), "graylog", SECRETS, &builtin(), &|| false)
        })
    };
    let sent = tracing::subscriber::with_default(subscriber(layer), run).unwrap();
    let results = sent.result.data.get("results").unwrap().to_compact();
    assert!(
        results.contains("\"status\":\"not_attempted\""),
        "{results}"
    );
    assert!(
        results.contains("not attempted: tenant eu failed"),
        "{results}"
    );
    let said = sent.result.data.get("error").and_then(Json::as_str);
    let said = said.unwrap_or_default();
    assert!(
        said.starts_with("Deployment to graylog failed on tenant eu: ")
            && said.contains("cannot block on the network runtime"),
        "{said}"
    );
    let log = log.text();
    let event = log
        .lines()
        .find(|line| line.contains("graylog_tenant_deployment_failed"))
        .unwrap_or_else(|| panic!("{log}"));
    assert!(event.contains("\"tenant\":\"eu\""), "{event}");
    assert!(
        event.contains("\"code\":\"graylog_tenant_unreachable\""),
        "{event}"
    );
    assert!(
        event.contains("cannot block on the network runtime"),
        "{event}"
    );
    assert!(
        net.requests("eu.invalid").is_empty(),
        "{:?}",
        net.requests("eu.invalid")
    );
}

#[test]
fn what_an_older_graylog_cannot_hold_is_warned_of_on_the_rule() {
    let (ws, net) = workspace(GRAYLOG, &["eu"]);
    let block = format!(
        "{}    summary: A process ran\n    tags:\n      - windows\n",
        (GRAYLOG.block)(1)
    );
    let text = rule("graylog", 1, "PRODUCTION", &block);
    write(ws.path(), "objects/rules/rule-1.yaml", &text);
    net.hook(|_, asked| {
        // Assumed: what a 7.0.16 server, which is not vulnerable, answers of itself.
        (asked.path == "/api/").then(|| Reply::json(200, &json!({"version": "7.0.16"})))
    });
    let run = deploy(ws.path(), &net, "graylog");
    assert_eq!(run.code, 0, "{}", run.log);
    assert!(run.warned, "{}", run.log);
    assert_eq!(run.row("eu", 1), "deployed ");
    let events = run.events("graylog_field_unsupported_version");
    let mut details: Vec<&str> = events
        .iter()
        .map(|event| {
            assert_eq!(event["uuid"], uuid(1), "{event}");
            assert_eq!(event["tenant"], "eu", "{event}");
            event["detail"].as_str().unwrap()
        })
        .collect();
    details.sort_unstable();
    assert_eq!(
        details,
        [
            "summary is left out: Graylog 7.0.16 has no event summary template (7.1 and later)",
            "tags are left out: Graylog 7.0.16 has no definition tags (7.2 and later)",
        ]
    );
}

#[test]
fn elastic_warns_of_suppression_the_licence_drops_and_of_techniques_outside_the_matrix() {
    let (ws, net) = workspace(ELASTIC, &["eu"]);
    configure(ws.path(), "elastic", |toml| toml + "suppression = false\n");
    let block = format!(
        "{}    suppression:\n      group_by: [host.name]\n",
        (ELASTIC.block)(1)
    );
    let suppressed = rule("elastic", 1, "PRODUCTION", &block);
    write(ws.path(), "objects/rules/rule-1.yaml", &suppressed);
    net.hook(|_, asked| {
        // Assumed: what Elasticsearch answers for a mapped field.
        asked.path.ends_with("/_field_caps").then(|| {
            let keyword = json!({"keyword": {"type": "keyword", "aggregatable": true}});
            let fields = json!({"host.name": keyword});
            Reply::json(200, &json!({"indices": ["logs-1"], "fields": fields}))
        })
    });
    let run = deploy(ws.path(), &net, "elastic");
    assert_eq!(run.code, 0, "{}", run.log);
    assert_eq!(run.row("eu", 1), "deployed ");
    assert!(run.warned, "{}", run.log);
    let events = run.events("suppression_omitted_basic_license");
    let [event] = events.as_slice() else {
        panic!("{}", run.log);
    };
    assert_eq!(event["rule"], "Rule 1");
    assert_eq!(event["rule_id"], uuid(1));
    assert_eq!(event["tenant"], "eu");

    // A technique of the industrial matrix is not sent, and the run warns.
    let (ws, net) = workspace(ELASTIC, &["eu"]);
    let outside = rule("elastic", 2, "PRODUCTION", &(ELASTIC.block)(2))
        .replace("description:", "techniques:\n- T0800\ndescription:");
    write(ws.path(), "objects/rules/rule-2.yaml", &outside);
    let run = deploy(ws.path(), &net, "elastic");
    assert_eq!(run.code, 0, "{}", run.log);
    assert_eq!(run.row("eu", 2), "deployed ");
    assert!(run.warned, "{}", run.log);
}

#[test]
fn a_wide_elastic_run_skips_a_rule_whose_status_is_inert() {
    let (ws, net) = workspace(ELASTIC, &["eu"]);
    rules(ws.path(), ELASTIC, &[2]);
    let inert = rule("elastic", 1, "DESIGN", &(ELASTIC.block)(1));
    write(ws.path(), "objects/rules/rule-1.yaml", &inert);
    let wide = ["--strategy", "PREVIEW", "--strategy", "RELEASE", "--wide"];
    let run = deploy_as(ws.path(), &net, "elastic", &[], &wide);
    assert_eq!(run.code, 0, "{}", run.log);
    assert_eq!(run.row("eu", 1), "skipped status DESIGN is inert");
    assert_eq!(run.row("eu", 2), "deployed ");
    assert_eq!(net.names("eu.invalid"), ["Rule 2"]);
}

/// A Bitdefender YARA block.
const YARA: &str = "    schema: platform::bitdefender::1.0\n    yara:\n      signature: |\n        \
                    rule A {\n          strings:\n            $a = \"evil\"\n          \
                    condition:\n            $a\n        }\n";

#[test]
fn gravityzones_yara_limit_refuses_the_yara_creates_and_keeps_every_other_rule() {
    // Under the limit, a YARA rule is created like any other.
    let (ws, net) = workspace(BITDEFENDER, &["eu"]);
    let one = rule("bitdefender", 1, "PRODUCTION", YARA);
    write(ws.path(), "objects/rules/rule-1.yaml", &one);
    let run = deploy(ws.path(), &net, "bitdefender");
    assert_eq!(run.code, 0, "{}", run.log);
    assert_eq!(run.row("eu", 1), "deployed ");
    assert_eq!(net.names("eu.invalid"), ["Rule 1"]);

    // 51 YARA rules and one custom rule: only the custom one is sent.
    let (ws, net) = workspace(BITDEFENDER, &["eu"]);
    for n in 1..=51 {
        let text = rule("bitdefender", n, "PRODUCTION", YARA);
        write(ws.path(), &format!("objects/rules/rule-{n}.yaml"), &text);
    }
    rules(ws.path(), BITDEFENDER, &[52]);
    let run = deploy(ws.path(), &net, "bitdefender");
    assert_eq!(run.code, 1, "{}", run.log);
    let refused = run.row("eu", 1);
    assert!(refused.starts_with("failed "), "{refused}");
    assert!(refused.contains("would leave 51 YARA rules"), "{refused}");
    assert_eq!(run.row("eu", 52), "deployed ");
    assert_eq!(net.names("eu.invalid"), ["Rule 52"]);
}

/// A Graylog rule with an exclusion, which a run records as applied.
fn excluding(n: u8) -> String {
    let block = format!(
        "{}    exclusions:\n      - name: builds\n        reason: r\n        owner: soc\n        \
         match:\n          - field: process_name\n            is: build.exe\n",
        (GRAYLOG.block)(n)
    );
    rule("graylog", n, "PRODUCTION", &block)
}

/// Where the applied exclusions of rule *n* are recorded.
fn record(n: u8) -> String {
    format!(".opentide/states/exclusions/{}.json", uuid(n))
}

#[test]
fn an_exclusion_record_that_does_not_read_is_replaced_and_said() {
    let (ws, net) = workspace(GRAYLOG, &["eu"]);
    write(ws.path(), "objects/rules/rule-1.yaml", &excluding(1));
    write(ws.path(), &record(1), "{\n");
    let run = deploy(ws.path(), &net, "graylog");
    assert_eq!(run.code, 0, "{}", run.log);
    assert!(run.warned, "{}", run.log);
    let events = run.events("exclusion_state_unreadable");
    let [event] = events.as_slice() else {
        panic!("{}", run.log);
    };
    assert_eq!(event["code"], "exclusion_state_unreadable");
    assert_eq!(event["uuid"], uuid(1));
    let detail = event["detail"].as_str().unwrap();
    let said = format!("{}.json did not read and was replaced: ", uuid(1));
    assert!(detail.contains(&said), "{detail}");
    let written = std::fs::read_to_string(ws.path().join(record(1))).unwrap();
    assert!(written.contains("\"builds\""), "{written}");
}

#[test]
fn exclusions_that_cannot_be_recorded_fail_the_rule_the_tenant_took() {
    let (ws, net) = workspace(GRAYLOG, &["eu"]);
    write(ws.path(), "objects/rules/rule-1.yaml", &excluding(1));
    rules(ws.path(), GRAYLOG, &[2]);
    // A folder stands where the record's file goes.
    std::fs::create_dir_all(ws.path().join(record(1))).unwrap();
    let run = deploy(ws.path(), &net, "graylog");
    assert_eq!(run.code, 1, "{}", run.log);
    let failed = run.row("eu", 1);
    let message = format!(
        "failed graylog took the rule {} on tenant \"eu\", but the applied exclusions could not \
         be recorded (",
        uuid(1)
    );
    assert!(failed.starts_with(&message), "{failed}");
    assert_eq!(
        run.events("deployment_state_write_failed").len(),
        1,
        "{}",
        run.log
    );
    assert_eq!(run.row("eu", 2), "deployed ");
    assert_eq!(net.names("eu.invalid"), ["Rule 1", "Rule 2"]);
}

#[test]
fn records_git_ignores_are_warned_of_once_and_only_when_there_is_something_to_keep() {
    let (ws, net) = workspace(GRAYLOG, &["aa", "bb"]);
    isolate::git(ws.path(), &["init", "-q"]);
    write(ws.path(), ".gitignore", ".opentide/states/exclusions/\n");
    // No exclusion, so nothing is kept and nothing is said.
    rules(ws.path(), GRAYLOG, &[2]);
    let run = deploy(ws.path(), &net, "graylog");
    assert_eq!(run.code, 0, "{}", run.log);
    assert!(
        run.events("deployment_state_ignored").is_empty(),
        "{}",
        run.log
    );
    assert!(!run.warned, "{}", run.log);

    for n in [1, 3] {
        let file = format!("objects/rules/rule-{n}.yaml");
        write(ws.path(), &file, &excluding(n));
    }
    let run = deploy(ws.path(), &net, "graylog");
    assert_eq!(run.code, 0, "{}", run.log);
    assert!(run.warned, "{}", run.log);
    // Two rules on two tenants have records: one warning for the run.
    let events = run.events("deployment_state_ignored");
    let [event] = events.as_slice() else {
        panic!("{}", run.log);
    };
    assert_eq!(event["code"], "deployment_state_ignored");
    let detail = event["detail"].as_str().unwrap();
    assert!(
        detail.starts_with("git ignores .opentide/states/exclusions/ (.gitignore:1: "),
        "{detail}"
    );
}

// Sysdig's `[[lists]]`: a stand-in of its own, answering every request.

/// The lists a Sysdig account holds, by id, and the requests it refuses.
#[derive(Clone, Default)]
struct Falco(Arc<Mutex<Lists>>);

#[derive(Default)]
struct Lists {
    held: BTreeMap<i64, serde_json::Value>,
    made: i64,
    /// Method, path, how many of them answer first, then `401`.
    refused: Vec<(&'static str, String, u32)>,
}

const LISTS: &str = "/api/secure/falco/lists";

impl Falco {
    fn holding(lists: &[(i64, &str, bool)]) -> Self {
        let falco = Self::default();
        for &(id, name, append) in lists {
            let list = json!({"id": id, "name": name, "append": append, "version": 1,
                "origin": "Secure UI", "items": {"items": ["x"]}});
            locked(&falco.0).held.insert(id, list);
        }
        falco
    }

    /// *method* on *path* answers `401`, after it answered *first* times.
    fn refuse(&self, method: &'static str, path: &str, first: u32) {
        locked(&self.0)
            .refused
            .push((method, path.to_owned(), first));
    }

    /// Assumed: the shapes of RFC 0029's recordings, as `deploy_definitions.rs`
    /// plays them.
    fn answer(&self, asked: &Asked) -> Reply {
        let mut lists = locked(&self.0);
        let refused = lists
            .refused
            .iter_mut()
            .find(|(method, path, _)| *method == asked.method && *path == asked.path);
        if let Some((_, _, first)) = refused {
            match first.checked_sub(1) {
                Some(left) => *first = left,
                None => return Reply::json(401, &json!({"message": "Unauthorized"})),
            }
        }
        let gone = Reply::json(404, &json!({"message": "not found"}));
        let Some(rest) = asked.path.strip_prefix(LISTS) else {
            return gone;
        };
        match (asked.method.as_str(), rest.trim_start_matches('/')) {
            ("POST", "") => {
                lists.made += 1;
                let id = 900 + lists.made;
                let mut list = asked.json();
                list["id"] = id.into();
                list["version"] = 1.into();
                list["origin"] = "Secure UI".into();
                lists.held.insert(id, list.clone());
                Reply::json(200, &list)
            }
            ("GET", "groups") => {
                let named: Vec<_> = lists
                    .held
                    .values()
                    .filter(|list| Some(list["name"].as_str().unwrap()) == asked.query("name"))
                    .cloned()
                    .collect();
                Reply::json(200, &named.into())
            }
            (method, id) => {
                let Some(list) = id.parse().ok().and_then(|id| lists.held.get(&id).cloned()) else {
                    return gone;
                };
                let id: i64 = id.parse().unwrap();
                match method {
                    "PUT" => {
                        let mut taken = asked.json();
                        taken["version"] = (list["version"].as_i64().unwrap() + 1).into();
                        taken["origin"] = list["origin"].clone();
                        lists.held.insert(id, taken.clone());
                        Reply::json(200, &taken)
                    }
                    "DELETE" => {
                        lists.held.remove(&id);
                        Reply {
                            status: 204,
                            body: String::new(),
                        }
                    }
                    _ => Reply::json(200, &list),
                }
            }
        }
    }
}

/// A workspace of Sysdig tenants `(name, strategy)`, each at `<name>.invalid`,
/// whose `[[lists]]` are *names*, each on every tenant of *on*.
fn sysdig(tenants: &[(&str, &str)], names: &[&str], on: &[&str]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let mut toml = "[platform]\nenabled = true\n".to_owned();
    for (name, strategy) in tenants {
        toml.push_str(&format!(
            "\n[[tenants]]\nname = \"{name}\"\nstrategies = [\"{strategy}\"]\n[tenants.setup]\n\
             url = \"https://{name}.invalid\"\napi_token = \"$TOKEN_{}\"\n",
            name.to_uppercase()
        ));
    }
    for name in names {
        toml.push_str(&format!(
            "\n[[lists]]\nname = \"{name}\"\ntenants = {}\nitems = [\"runner\"]\n",
            json!(on)
        ));
    }
    write(
        dir.path(),
        ".opentide/configurations/platforms/sysdig.toml",
        &toml,
    );
    dir
}

/// Every token a Sysdig tenant of these tests may name.
const TOKENS: &[(&str, &str)] = &[
    ("TOKEN_EU3", "token"),
    ("TOKEN_BB", "token"),
    ("TOKEN_STAGE", "token"),
];

/// Where the state of *tenant*'s Sysdig lists is kept.
fn falco_state(tenant: &str) -> String {
    format!(".opentide/states/sysdig-falco/{tenant}.json")
}

/// The state file of *tenant* records *lists*, `(id, name, append)`.
fn state_of_lists(ws: &Path, tenant: &str, lists: &[(i64, &str, bool)]) {
    let entries: Vec<_> = lists
        .iter()
        .map(|(id, name, append)| {
            json!({"append": append, "id": id.to_string(), "kind": "list", "name": name,
                "version": 1})
        })
        .collect();
    let state = json!({"entries": entries, "schema": "sysdig.falco.state::1.0", "tenant": tenant});
    write(ws, &falco_state(tenant), &format!("{state:#}\n"));
}

/// A net whose every request *falco* answers.
fn serving(falco: &Falco) -> Net {
    let net = Net::default();
    let falco = falco.clone();
    net.hook(move |_, asked| Some(falco.answer(asked)));
    net
}

/// Each row of a Sysdig run, as `name status why`.
fn entry_rows(document: &serde_json::Value) -> Vec<String> {
    let rows = document.as_array().unwrap().iter();
    rows.map(|row| {
        let text = |key: &str| row[key].as_str().unwrap_or("").to_owned();
        format!(
            "{} {} {}{}",
            text("name"),
            text("status"),
            text("error"),
            text("reason")
        )
    })
    .collect()
}

/// `opentide --json deploy --platform sysdig --all` with both strategies and
/// *extra*, and the variables *env*.
fn deploy_sysdig(
    ws: &Path,
    net: &Net,
    env: &[(&str, &str)],
    extra: &[&str],
) -> (i32, Vec<String>, String) {
    let _one = locked(&ONE_AT_A_TIME);
    let _installed = transport::install(Arc::new(net.clone()));
    let mut argv = vec!["--json", "deploy", "--platform", "sysdig", "--all"];
    argv.extend(extra);
    let ran = cli::Cli::at(ws).home().envs(TOKENS).envs(env).run(&argv);
    let document = ran.json();
    assert!(document["results"].is_array(), "{}", ran.stdout);
    (ran.code, entry_rows(&document["results"]), ran.stderr)
}

const BOTH: &[&str] = &["--strategy", "PREVIEW", "--strategy", "RELEASE"];

/// The lists' rows of a run inside this process, stopped when *interrupted*
/// says so.
fn sysdig_interrupted(
    ws: &Path,
    net: &Net,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> Vec<String> {
    let _one = locked(&ONE_AT_A_TIME);
    let _installed = transport::install(Arc::new(net.clone()));
    let sent = library_run(ws, "sysdig", TOKENS, &builtin(), interrupted);
    let results = sent.result.data.get("results").unwrap().to_compact();
    entry_rows(&serde_json::from_str(&results).unwrap())
}

#[test]
fn a_tenant_that_refuses_a_list_gets_nothing_more_and_the_next_tenant_is_written() {
    let ws = sysdig(
        &[("bb", "RELEASE"), ("eu3", "RELEASE")],
        &["aa_list", "bb_list"],
        &["bb", "eu3"],
    );
    // An append that left the file, on the tenant that will have refused.
    state_of_lists(ws.path(), "bb", &[(13, "gone_list", true)]);
    // Two accounts: `bb` refuses every create.
    let refusing = Falco::holding(&[(13, "gone_list", true)]);
    refusing.refuse("POST", LISTS, 0);
    let other = Falco::default();
    let net = Net::default();
    net.hook(move |host, asked| {
        let account = if host == "bb.invalid" {
            &refusing
        } else {
            &other
        };
        Some(account.answer(asked))
    });
    let (code, rows, log) = deploy_sysdig(ws.path(), &net, &[], BOTH);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    let failed = rows
        .iter()
        .find(|row| row.starts_with("aa_list failed "))
        .unwrap_or_else(|| panic!("{rows:?}"));
    assert!(failed.contains("401"), "{failed}");
    // Its second list is not asked for, and what left the file stays.
    let posts: Vec<String> = net
        .requests("bb.invalid")
        .into_iter()
        .filter(|request| !request.starts_with("GET"))
        .collect();
    assert_eq!(posts.len(), 1, "{posts:?}");
    assert!(
        !net.requests("bb.invalid")
            .iter()
            .any(|request| request.contains("/lists/13")),
        "{:?}",
        net.requests("bb.invalid")
    );
}

#[test]
fn an_interrupt_between_two_lists_writes_no_more() {
    let ws = sysdig(&[("eu3", "RELEASE")], &["aa_list", "bb_list"], &["eu3"]);
    let falco = Falco::default();
    let net = Net::default();
    let pressed = Arc::new(AtomicBool::new(false));
    let press = pressed.clone();
    net.hook(move |_, asked| {
        if asked.method == "POST" {
            press.store(true, Ordering::SeqCst);
        }
        Some(falco.answer(asked))
    });
    sysdig_interrupted(ws.path(), &net, &|| pressed.load(Ordering::SeqCst));
    let posts: Vec<String> = net
        .requests("eu3.invalid")
        .into_iter()
        .filter(|request| request.starts_with("POST"))
        .collect();
    assert_eq!(posts.len(), 1, "{posts:?}");
}

/// What a run asked to delete of the tenant at *host*.
fn deleted(net: &Net, host: &str) -> Vec<String> {
    let requests = net.requests(host).into_iter();
    requests
        .filter(|request| request.starts_with("DELETE"))
        .collect()
}

#[test]
fn an_interrupt_between_two_lists_that_left_the_file_deletes_no_more() {
    let ws = sysdig(&[("eu3", "RELEASE")], &[], &[]);
    let gone = [(13, "gone_one", true), (14, "gone_two", true)];
    state_of_lists(ws.path(), "eu3", &gone);
    let falco = Falco::holding(&gone);
    let net = Net::default();
    let pressed = Arc::new(AtomicBool::new(false));
    let press = pressed.clone();
    net.hook(move |_, asked| {
        if asked.method == "DELETE" {
            press.store(true, Ordering::SeqCst);
        }
        Some(falco.answer(asked))
    });
    let rows = sysdig_interrupted(ws.path(), &net, &|| pressed.load(Ordering::SeqCst));
    // The second entry was never begun: it is not one that failed.
    assert_eq!(
        rows,
        [
            "gone_one deployed ",
            "gone_two not_attempted not attempted after a failure"
        ]
    );
    let deleted = deleted(&net, "eu3.invalid");
    assert_eq!(deleted.len(), 1, "{:?}", net.requests("eu3.invalid"));
}

#[test]
fn a_tenant_that_refuses_a_delete_is_asked_nothing_more() {
    let ws = sysdig(&[("eu3", "RELEASE")], &[], &[]);
    let gone = [(13, "gone_one", true), (14, "gone_two", true)];
    state_of_lists(ws.path(), "eu3", &gone);
    let falco = Falco::holding(&gone);
    falco.refuse("DELETE", &format!("{LISTS}/13"), 0);
    let net = serving(&falco);
    let (code, rows, log) = deploy_sysdig(ws.path(), &net, &[], BOTH);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    let failed = rows
        .iter()
        .find(|row| row.starts_with("gone_one failed "))
        .unwrap_or_else(|| panic!("{rows:?}"));
    assert!(failed.contains("401"), "{failed}");
    let requests = net.requests("eu3.invalid");
    assert!(
        !requests.iter().any(|request| request.contains("/lists/14")),
        "{requests:?}"
    );
}

#[test]
fn an_update_that_landed_is_named_when_the_read_back_fails() {
    let ws = sysdig(&[("eu3", "RELEASE")], &["aa_list"], &["eu3"]);
    let held = [(13, "aa_list", false)];
    state_of_lists(ws.path(), "eu3", &held);
    let falco = Falco::holding(&held);
    // The read before the write answers, the one after it does not.
    falco.refuse("GET", &format!("{LISTS}/13"), 1);
    let net = serving(&falco);
    let (code, rows, log) = deploy_sysdig(ws.path(), &net, &[], BOTH);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    let [row] = rows.as_slice() else {
        panic!("{rows:?}\n{log}");
    };
    assert!(row.starts_with("aa_list failed "), "{row}");
    assert!(row.ends_with(" (applied: list 13 updated)"), "{row}");
}

#[test]
fn a_list_production_names_that_the_tenant_holds_as_another_says_where_to_look() {
    // `stage` is the same account as `eu3`, whose state file binds the list.
    let ws = sysdig(
        &[("stage", "PREVIEW"), ("eu3", "RELEASE")],
        &["aa_list"],
        &["stage"],
    );
    let file = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let toml = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, toml.replace("stage.invalid", "eu3.invalid")).unwrap();
    // A rule that names the list, so a preview run writes it.
    let tuning = "    schema: platform::sysdig::1.0\n    append_to_rule: Terminal shell in \
                  container\n    condition: and not proc.name in (aa_list)\n";
    let tuning = rule("sysdig", 1, "STAGING", tuning);
    write(ws.path(), "objects/rules/rule-1.yaml", &tuning);
    state_of_lists(ws.path(), "eu3", &[(13, "aa_list", false)]);
    let net = serving(&Falco::holding(&[(13, "other_list", false)]));
    let preview = ["--strategy", "PREVIEW"];
    let (code, rows, log) = deploy_sysdig(ws.path(), &net, PULL_REQUEST, &preview);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    let failed = rows
        .iter()
        .find(|row| row.starts_with("aa_list failed "))
        .unwrap_or_else(|| panic!("{rows:?}\n{log}"));
    assert!(
        failed.ends_with(
            ": production's state file names this id for the entry, and the tenant's entry \
             under it is another one now; fix it on the tenant, or remove the entry from \
             .opentide/states/sysdig-falco/eu3.json"
        ),
        "{failed}"
    );
}

/// Runs the test *name* of this binary again in a process whose file size
/// limit is zero: it reads every file and can write none, as root too.
/// `true` in that process, where the test goes on with the workspace given.
fn without_writes(name: &str, ws: &Path) {
    let child = std::process::Command::new("sh")
        .args(["-c", "trap '' XFSZ; ulimit -S -f 0; exec \"$0\" \"$@\""])
        .arg(std::env::current_exe().unwrap())
        .args(["--exact", name, "--nocapture"])
        .env(NO_WRITES, ws)
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&child.stdout);
    assert!(
        child.status.success() && said.contains("1 passed"),
        "{said}\n{}",
        String::from_utf8_lossy(&child.stderr)
    );
}

/// Takes the process's file size limit back off once it has been tested, so
/// that a coverage run can write its counts as the process ends. Where there
/// is no `prlimit` the counts are lost, not the test.
fn writes_again() {
    let pid = std::process::id().to_string();
    let _ = std::process::Command::new("prlimit")
        .args(["--pid", &pid, "--fsize=unlimited:"])
        .status();
}

/// The workspace of a process started by [`without_writes`].
const NO_WRITES: &str = "OPENTIDE_TEST_NO_WRITES";

#[test]
fn a_retired_base_whose_appends_cannot_be_forgotten_is_said_and_fails_the_run() {
    let held = [(13, "gone_list", false), (14, "gone_list", true)];
    if let Some(ws) = std::env::var_os(NO_WRITES) {
        let net = serving(&Falco::holding(&held));
        let release = ["--strategy", "RELEASE", "--retire-definitions"];
        let (code, rows, log) = deploy_sysdig(Path::new(&ws), &net, &[], &release);
        assert_eq!(code, 1, "{rows:?}\n{log}");
        let forgot: Vec<&str> = log
            .lines()
            .filter(|line| line.contains("\"event\":\"deployment_state_write_failed\""))
            .collect();
        let [forgot] = forgot.as_slice() else {
            panic!("{rows:?}\n{log}");
        };
        assert!(forgot.contains("eu3.json"), "{forgot}");
        writes_again();
        return;
    }
    let ws = sysdig(&[("eu3", "RELEASE")], &[], &[]);
    state_of_lists(ws.path(), "eu3", &held);
    let lists = r#"[{"appends":[14],"ids":[13,14],"items":["x"],"managed":[],"name":"gone_list"}]"#;
    let meta = r#"{"taken":"2026-12-11T00:00:00Z","tenant":"eu3","url":"https://eu3.invalid"}"#;
    for (file, body) in [
        ("meta.json", meta),
        ("policies.json", "[]"),
        ("rules.json", "[]"),
        ("macros.json", "[]"),
        ("lists.json", lists),
    ] {
        write(
            ws.path(),
            &format!(".opentide/catalogs/sysdig/eu3/{file}"),
            body,
        );
    }
    without_writes(
        "a_retired_base_whose_appends_cannot_be_forgotten_is_said_and_fails_the_run",
        ws.path(),
    );
}

#[test]
fn a_carbon_black_rule_with_no_query_sends_nothing_and_the_next_one_deploys() {
    let (ws, net) = workspace(CARBON_BLACK, &["eu"]);
    rules(ws.path(), CARBON_BLACK, &[2]);
    let without = rule("carbon_black_cloud", 1, "PRODUCTION", "    tags: [a]\n");
    write(ws.path(), "objects/rules/rule-1.yaml", &without);
    let run = deploy(ws.path(), &net, "carbon_black_cloud");
    assert_eq!(run.code, 0, "{}", run.log);
    // Its status is not asserted: it reads `deployed` today, which is wrong.
    // The rule has its own result all the same, not the run's fallback.
    let row = run.row("eu", 1);
    assert!(
        !row.starts_with("failed") && !row.starts_with("not_attempted"),
        "{row}"
    );
    assert!(!row.contains("not reported by the engine"), "{row}");
    assert_eq!(run.row("eu", 2), "deployed ");
    assert_eq!(net.names("eu.invalid"), ["Rule 2"]);
    let requests = net.requests("eu.invalid");
    assert!(
        !requests.iter().any(|request| request.contains(&uuid(1))),
        "{requests:?}"
    );
}

/// Two Carbon Black Cloud tenants, `aa` and `bb`, at one address, the second
/// of whose setup goes through *edit*.
fn one_watchlist(edit: impl Fn(&str) -> String) -> (tempfile::TempDir, Net) {
    let (ws, net) = workspace(CARBON_BLACK, &["aa", "bb"]);
    configure(ws.path(), "carbon_black_cloud", |toml| {
        let (first, second) = toml.split_at(toml.find("name = \"bb\"").unwrap());
        format!(
            "{first}{}",
            edit(&second.replace("bb.invalid", "aa.invalid"))
        )
    });
    rules(ws.path(), CARBON_BLACK, &[1]);
    (ws, net)
}

#[test]
fn a_watchlist_two_tenants_share_is_said_with_the_rule_and_the_tenant() {
    let (ws, net) = one_watchlist(str::to_owned);
    let run = deploy(ws.path(), &net, "carbon_black_cloud");
    assert_eq!(run.code, 1, "{}", run.log);
    for tenant in ["aa", "bb"] {
        let row = run.row(tenant, 1);
        assert!(
            row.starts_with("failed carbon_black_tenant_watchlist_shared: "),
            "{row}"
        );
    }
    let events = run.events("carbon_black_tenant_watchlist_shared");
    let [first, _] = events.as_slice() else {
        panic!("{}", run.log);
    };
    assert_eq!(first["code"], "carbon_black_tenant_watchlist_shared");
    assert_eq!(first["uuid"], uuid(1));
    assert_eq!(first["platform"], "carbon_black_cloud");
    let detail = first["detail"].as_str().unwrap();
    assert!(
        run.row("aa", 1).ends_with(detail),
        "{detail}: {:?}",
        run.rows
    );
    assert!(
        net.requests("aa.invalid")
            .iter()
            .all(|r| r.starts_with("GET"))
    );
}

#[test]
fn a_tenant_whose_organization_cannot_be_told_shares_no_watchlist() {
    let (ws, net) = one_watchlist(|setup| setup.replace("org_key = \"ORGKEY01\"\n", ""));
    let run = deploy(ws.path(), &net, "carbon_black_cloud");
    assert_eq!(run.row("aa", 1), "deployed ", "{}", run.log);
    let other = run.row("bb", 1);
    assert!(!other.contains("watchlist_shared"), "{other}");
    assert_eq!(net.names("aa.invalid"), ["Rule 1"]);
}

#[test]
fn a_harfanglab_block_with_neither_kind_is_skipped_and_the_next_one_deploys() {
    let (ws, net) = workspace(HARFANGLAB, &["eu"]);
    rules(ws.path(), HARFANGLAB, &[2]);
    let neither = rule(
        "harfanglab",
        1,
        "PRODUCTION",
        "    schema: platform::harfanglab::1.0\n",
    );
    write(ws.path(), "objects/rules/rule-1.yaml", &neither);
    let run = deploy(ws.path(), &net, "harfanglab");
    assert_eq!(run.code, 0, "{}", run.log);
    assert_eq!(run.row("eu", 1), "skipped neither a sigma nor a yara rule");
    assert_eq!(run.row("eu", 2), "deployed ", "{}", run.log);
    assert_eq!(net.names("eu.invalid"), ["Rule 2"]);
}

#[test]
fn a_platform_the_registry_has_no_engine_for_fails_its_rules() {
    let (ws, net) = workspace(CARBON_BLACK, &["eu"]);
    rules(ws.path(), CARBON_BLACK, &[1]);
    let _one = locked(&ONE_AT_A_TIME);
    let _installed = transport::install(Arc::new(net.clone()));
    let sent = library_run(
        ws.path(),
        "carbon_black_cloud",
        SECRETS,
        &Registry::new(),
        &|| false,
    );
    let results = sent.result.data.get("results").unwrap().to_compact();
    assert!(results.contains("\"status\":\"failed\""), "{results}");
    assert!(
        results.contains("Cannot find a deployment engine for carbon_black_cloud"),
        "{results}"
    );
    assert!(net.requests("eu.invalid").is_empty());
}

/// A stand-in Splunk tenant: its macro stanzas, and the requests it refuses.
#[derive(Clone, Default)]
struct Conf(Arc<Mutex<Stanzas>>);

#[derive(Default)]
struct Stanzas {
    held: BTreeMap<String, serde_json::Value>,
    /// Method, the end of the path, the status it answers.
    refused: Vec<(&'static str, String, u16)>,
}

const MACRO_STANZAS: &str = "/servicesNS/nobody/search/configs/conf-macros";

impl Conf {
    fn refuse(&self, method: &'static str, path_end: &str, status: u16) {
        locked(&self.0)
            .refused
            .push((method, path_end.to_owned(), status));
    }

    /// Assumed: what `deploy_splunk_macros.rs` plays of `configs/conf-macros`.
    fn answer(&self, asked: &Asked) -> Reply {
        let mut conf = locked(&self.0);
        let refused = conf
            .refused
            .iter()
            .find(|(method, end, _)| *method == asked.method && asked.path.ends_with(end.as_str()));
        let message = |text: &str| json!({"messages": [{"type": "ERROR", "text": text}]});
        if let Some(&(_, _, status)) = refused {
            return Reply::json(status, &message("refused"));
        }
        let gone = Reply::json(404, &message("Could not find object"));
        if asked.path == "/servicesNS/-/-/saved/searches" {
            return Reply::json(200, &json!({"entry": []}));
        }
        if asked.path == "/servicesNS/-/-/configs/conf-macros" {
            let all: Vec<_> = conf.held.values().cloned().collect();
            return Reply::json(200, &json!({"entry": all}));
        }
        let Some(rest) = asked.path.strip_prefix(MACRO_STANZAS) else {
            return gone;
        };
        let form: BTreeMap<String, String> = url::form_urlencoded::parse(asked.body.as_bytes())
            .into_owned()
            .collect();
        let rest = rest.trim_start_matches('/');
        let (stanza, acl) = match rest.strip_suffix("/acl") {
            Some(stanza) => (stanza, true),
            None => (rest, false),
        };
        if stanza.is_empty() {
            let name = form["name"].clone();
            let entry = json!({"name": name, "updated": "2026-12-17T10:00:00+00:00",
                "content": {"definition": form["definition"], "args": "", "iseval": "0",
                    "validation": "", "errormsg": "", "description": "", "disabled": "0"},
                "acl": {"app": "search", "owner": "nobody", "sharing": "app",
                    "removable": "1"}});
            conf.held.insert(name, entry.clone());
            return Reply::json(201, &json!({"entry": [entry]}));
        }
        if asked.method == "DELETE" {
            conf.held.remove(stanza);
            return Reply::json(200, &json!({"entry": []}));
        }
        let Some(entry) = conf.held.get_mut(stanza) else {
            return gone;
        };
        if asked.method == "POST" {
            for (key, value) in &form {
                let member = if acl { "acl" } else { "content" };
                entry[member][key] = value.clone().into();
            }
        }
        Reply::json(200, &json!({"entry": [entry]}))
    }
}

/// A net whose every request *conf* answers.
fn splunking(conf: &Conf) -> Net {
    let net = Net::default();
    let conf = conf.clone();
    net.hook(move |_, asked| Some(conf.answer(asked)));
    net
}

/// Writes the workspace's Splunk tenant `eu` with a macro of each of
/// *names*, whose definition is `index=<value>`.
fn macros(ws: &Path, names: &[&str], value: &str) {
    let mut toml = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"eu\"\n\
        strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nurl = \"splunk.invalid\"\n\
        app = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n"
        .to_owned();
    for name in names {
        toml.push_str(&format!(
            "\n[[macros]]\nname = \"{name}\"\ndefinition = \"index={value}\"\n\
             tenants = [\"eu\"]\n"
        ));
    }
    write(ws, ".opentide/configurations/platforms/splunk.toml", &toml);
}

const SPLUNK_TOKEN: &[(&str, &str)] = &[("SPLUNK_TOKEN", "token")];

/// `opentide --json deploy --platform splunk --all` with both strategies and
/// the variables *env*.
fn deploy_splunk(ws: &Path, net: &Net, env: &[(&str, &str)]) -> (i32, Vec<String>, String) {
    deploy_splunk_with(ws, net, env, &[])
}

/// [`deploy_splunk`] with the arguments *extra*.
fn deploy_splunk_with(
    ws: &Path,
    net: &Net,
    env: &[(&str, &str)],
    extra: &[&str],
) -> (i32, Vec<String>, String) {
    let _one = locked(&ONE_AT_A_TIME);
    let _installed = transport::install(Arc::new(net.clone()));
    let mut argv = vec!["--json", "deploy", "--platform", "splunk", "--all"];
    argv.extend(BOTH);
    argv.extend(extra);
    let ran = cli::Cli::at(ws)
        .home()
        .envs(SPLUNK_TOKEN)
        .envs(env)
        .run(&argv);
    let document = ran.json();
    assert!(document["results"].is_array(), "{}", ran.stdout);
    (ran.code, entry_rows(&document["results"]), ran.stderr)
}

/// The rows of a run inside this process that is interrupted once a request
/// *press* picks has been sent.
fn splunk_interrupted(
    ws: &Path,
    conf: &Conf,
    press: impl Fn(&Asked) -> bool + Send + 'static,
) -> (Net, Vec<String>) {
    let net = Net::default();
    let pressed = Arc::new(AtomicBool::new(false));
    let (conf, now) = (conf.clone(), pressed.clone());
    net.hook(move |_, asked| {
        if press(asked) {
            now.store(true, Ordering::SeqCst);
        }
        Some(conf.answer(asked))
    });
    let _one = locked(&ONE_AT_A_TIME);
    let _installed = transport::install(Arc::new(net.clone()));
    let stop = move || pressed.load(Ordering::SeqCst);
    let sent = library_run_of(ws, "splunk", SPLUNK_TOKEN, &builtin(), &stop, true);
    let results = sent.result.data.get("results").unwrap().to_compact();
    (net, entry_rows(&serde_json::from_str(&results).unwrap()))
}

/// The requests of the tenant about the macro *name*.
fn about(net: &Net, name: &str) -> Vec<String> {
    let requests = net.requests("splunk.invalid").into_iter();
    requests.filter(|request| request.contains(name)).collect()
}

fn two_macros() -> (tempfile::TempDir, Conf) {
    let ws = tempfile::tempdir().unwrap();
    macros(ws.path(), &["alpha", "beta"], "main");
    (ws, Conf::default())
}

const RETIRE: &[&str] = &["--retire-definitions"];

/// A workspace whose two macros were deployed, synced into the tenant's
/// snapshot, and then left the file.
fn two_dropped_macros() -> (tempfile::TempDir, Conf) {
    let (ws, conf) = two_macros();
    let (code, rows, log) = deploy_splunk(ws.path(), &splunking(&conf), &[]);
    assert_eq!(code, 0, "{rows:?}\n{log}");
    {
        let _one = locked(&ONE_AT_A_TIME);
        let _installed = transport::install(Arc::new(splunking(&conf)));
        let ran = cli::Cli::at(ws.path())
            .home()
            .envs(SPLUNK_TOKEN)
            .run(&["sync", "splunk"]);
        assert_eq!(ran.code, 0, "{}{}", ran.stdout, ran.stderr);
    }
    macros(ws.path(), &[], "main");
    (ws, conf)
}

#[test]
fn a_tenant_that_will_not_answer_about_a_macro_is_sent_nothing_more() {
    let (ws, conf) = two_macros();
    let text = rule(
        "splunk",
        1,
        "PRODUCTION",
        "    query: index=main\n    scheduling:\n      schedule:\n        cron: \"0 * * * *\"\n",
    );
    write(ws.path(), "objects/rules/rule-1.yaml", &text);
    conf.refuse("GET", "/conf-macros/alpha", 401);
    let net = splunking(&conf);
    let (code, rows, log) = deploy_splunk(ws.path(), &net, &[]);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    assert!(
        rows[0].starts_with("alpha failed ") && rows[0].contains("401"),
        "{rows:?}"
    );
    assert_eq!(
        rows[1..],
        [
            "Rule 1 not_attempted not attempted: tenant eu failed",
            "beta not_attempted not attempted: tenant eu failed"
        ]
    );
    assert_eq!(about(&net, "beta"), Vec::<String>::new());
    assert_eq!(about(&net, "saved/searches"), Vec::<String>::new());
}

#[test]
fn an_interrupt_between_two_macros_writes_no_more() {
    let (ws, conf) = two_macros();
    let (net, rows) = splunk_interrupted(ws.path(), &conf, |asked| asked.method == "POST");
    assert_eq!(about(&net, "beta"), Vec::<String>::new(), "{rows:?}");
    assert!(
        !rows.iter().any(|row| row.starts_with("beta failed")),
        "{rows:?}"
    );
}

#[test]
fn an_interrupt_between_two_macros_that_left_the_file_retires_no_more() {
    let (ws, conf) = two_dropped_macros();
    let (net, rows) = splunk_interrupted(ws.path(), &conf, |asked| asked.method == "DELETE");
    let asked = net.requests("splunk.invalid");
    assert!(
        asked.iter().any(|request| request.starts_with("DELETE")),
        "{rows:?}\n{asked:?}"
    );
    assert_eq!(
        about(&net, "/conf-macros/beta"),
        Vec::<String>::new(),
        "{rows:?}"
    );
    assert!(
        !rows.iter().any(|row| row.starts_with("beta failed")),
        "{rows:?}"
    );
}

#[test]
fn a_stopped_tenants_dropped_macros_are_left_alone() {
    let (ws, conf) = two_macros();
    let (code, rows, log) = deploy_splunk(ws.path(), &splunking(&conf), &[]);
    assert_eq!(code, 0, "{rows:?}\n{log}");
    macros(ws.path(), &["alpha"], "other");
    conf.refuse("POST", "/conf-macros/alpha", 401);
    let net = splunking(&conf);
    let (code, rows, log) = deploy_splunk(ws.path(), &net, &[]);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    assert_eq!(rows.len(), 1, "{rows:?}");
    assert!(rows[0].starts_with("alpha failed "), "{rows:?}");
    assert_eq!(about(&net, "beta"), Vec::<String>::new());
}

#[test]
fn a_tenant_that_will_not_answer_about_a_dropped_macro_is_asked_nothing_more() {
    let (ws, conf) = two_dropped_macros();
    conf.refuse("GET", "/conf-macros/alpha", 401);
    let net = splunking(&conf);
    let (code, rows, log) = deploy_splunk_with(ws.path(), &net, &[], RETIRE);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    assert!(
        rows[0].starts_with("alpha failed ") && rows[0].contains("401"),
        "{rows:?}"
    );
    assert!(
        !rows.iter().any(|row| row.starts_with("beta deployed")),
        "{rows:?}"
    );
    assert_eq!(about(&net, "/conf-macros/beta"), Vec::<String>::new());
}

#[test]
fn a_macro_whose_sharing_is_refused_says_that_its_create_landed() {
    let (ws, conf) = two_macros();
    let path = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let toml = std::fs::read_to_string(&path).unwrap();
    std::fs::write(
        &path,
        toml.replacen(
            "tenants = [\"eu\"]",
            "tenants = [\"eu\"]\nsharing = \"global\"",
            1,
        ),
    )
    .unwrap();
    conf.refuse("POST", "/conf-macros/alpha/acl", 400);
    let (code, rows, log) = deploy_splunk(ws.path(), &splunking(&conf), &[]);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    let failed = rows
        .iter()
        .find(|row| row.starts_with("alpha failed "))
        .unwrap();
    assert!(
        failed.ends_with(" (applied: macro 'alpha' in app search created)"),
        "{failed}"
    );
}

#[test]
fn a_macro_whose_state_cannot_be_written_fails_the_run() {
    if let Some(ws) = std::env::var_os(NO_WRITES) {
        let net = splunking(&Conf::default());
        let (code, rows, log) = deploy_splunk(Path::new(&ws), &net, &[]);
        assert_eq!(code, 1, "{rows:?}\n{log}");
        assert!(
            rows[0].starts_with("alpha failed deployment_state_write_failed"),
            "{rows:?}"
        );
        writes_again();
        return;
    }
    let (ws, _) = two_macros();
    without_writes(
        "a_macro_whose_state_cannot_be_written_fails_the_run",
        ws.path(),
    );
}

#[test]
fn a_pull_requests_macro_that_cannot_be_recorded_says_what_splunk_holds() {
    if let Some(ws) = std::env::var_os(NO_WRITES) {
        let change =
            r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#;
        let mut env = PULL_REQUEST.to_vec();
        env.push(("INFLIGHT_CHANGE_JSON", change));
        let net = splunking(&Conf::default());
        let (code, rows, log) = deploy_splunk(Path::new(&ws), &net, &env);
        assert_eq!(code, 1, "{rows:?}\n{log}");
        assert!(
            rows[0].starts_with(
                "alpha failed deployment_state_write_failed: Splunk holds the macro 'alpha' \
                 in app search on tenant eu, but the inflight record could not be written ("
            ),
            "{rows:?}"
        );
        assert!(rows[0].contains("The macro was not removed"), "{rows:?}");
        writes_again();
        return;
    }
    let (ws, _) = two_macros();
    without_writes(
        "a_pull_requests_macro_that_cannot_be_recorded_says_what_splunk_holds",
        ws.path(),
    );
}

/// A Sysdig tenant that fails on a definition is sent none of its rules.
#[test]
fn a_tenant_that_refuses_a_definition_is_sent_none_of_its_rules() {
    let ws = sysdig(&[("eu3", "RELEASE")], &["aa_list"], &["eu3"]);
    let block = "    condition: spawned_process and container\n    policies: [7]\n";
    let text = rule("sysdig", 1, "PRODUCTION", block);
    write(ws.path(), "objects/rules/rule-1.yaml", &text);
    let falco = Falco::default();
    falco.refuse("POST", LISTS, 0);
    let net = serving(&falco);
    let (code, rows, log) = deploy_sysdig(ws.path(), &net, &[], BOTH);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    assert!(
        rows.iter()
            .any(|row| row.starts_with("Rule 1 not_attempted ")),
        "{rows:?}"
    );
    let asked = net.requests("eu3.invalid");
    assert!(
        asked
            .last()
            .is_some_and(|request| request.starts_with("POST /api/secure/falco/lists")),
        "{asked:?}"
    );
}

/// A Sysdig rule that does not compile says why after its name, with no code
/// in front: only the missing-policy error leads with one.
#[test]
fn a_sysdig_rule_that_does_not_compile_says_why_after_its_name() {
    let ws = sysdig(&[("eu3", "RELEASE")], &[], &[]);
    // A list with a null item: Falco has no text for it.
    let block = "    condition: proc.name in (bad)\n    lists:\n    - name: bad\n      \
                 items: [null]\n    policies: [7]\n";
    let text = rule("sysdig", 1, "PRODUCTION", block);
    write(ws.path(), "objects/rules/rule-1.yaml", &text);
    let net = Net::default();
    net.hook(|_, _| {
        Some(Reply::json(
            200,
            &json!([{"id": 7, "name": "p", "ruleNames": []}]),
        ))
    });
    let (code, rows, log) = deploy_sysdig(ws.path(), &net, &[], BOTH);
    assert_eq!(code, 1, "{rows:?}\n{log}");
    let start = format!(
        "Rule 1 failed Rule {} (Rule 1): list \"bad\": a value is null",
        uuid(1)
    );
    assert!(rows[0].starts_with(&start), "{rows:?}");
}
