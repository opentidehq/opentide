//! #5167: a key that no model names, in a file a command reads, stops the
//! command before it reaches a tenant. A misspelt `strategies` used to open a
//! staging-only tenant to a `RELEASE` run.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::{Cli, Ran};

use std::path::Path;

const RULE: &str = "name: Sentinel rule\nmetadata:\n  uuid: 00000000-0000-4000-8167-000000000001\n  \
    schema: rule::1.0\n  version: 1\ndescription: d\nresponse:\n  alert_severity: High\n\
    configurations:\n  sentinel:\n    status: PRODUCTION\n    query: SecurityEvent\n    \
    scheduling:\n      frequency: PT1H\n      lookback: PT1H\n    alert:\n      \
    create_incident: true\n    grouping:\n      event: SingleAlert\n      alert:\n        \
    enabled: false\n";

/// Every command that reads the tenants, and its exit code for a
/// configuration it refuses.
const COMMANDS: [(&[&str], i32); 5] = [
    (
        &["deploy", "--strategy", "RELEASE", "--all", "--dry-run"],
        1,
    ),
    (
        &[
            "validate",
            "query",
            "--live",
            "--platform",
            "sentinel",
            "--strategy",
            "RELEASE",
        ],
        1,
    ),
    (&["drift"], 2),
    (&["backtest", "--all"], 2),
    (&["generate", "docs"], 1),
];

/// Sentinel's file: its tenant's *keys*, then the rest of the file.
fn sentinel(keys: &str) -> String {
    format!(
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n{keys}\n[tenants.setup]\n\
         resource_group = \"rg\"\nworkspace_name = \"soc\"\n\
         workspace_id = \"11111111-2222-4333-8444-555555555555\"\nazure_tenant_id = \"t\"\n\
         azure_subscription_id = \"s\"\nazure_client_id = \"c\"\n\
         azure_client_secret = \"$SECRET\"\n"
    )
}

/// A workspace of one production rule and the configuration *files*.
fn workspace(files: &[(&str, &str)]) -> tempfile::TempDir {
    let ws = tempfile::tempdir().unwrap();
    let write = |path: &str, text: &str| {
        let path = ws.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write("objects/rules/rule.yaml", RULE);
    for (file, text) in files {
        write(&format!(".opentide/configurations/{file}"), text);
    }
    ws
}

fn run(ws: &Path, args: &[&str]) -> Ran {
    let mut words = vec!["--json"];
    words.extend(args);
    Cli::at(ws).run(&words)
}

/// Asserts that *args* is refused for *message*, with *exit*.
fn refused(ws: &Path, args: &[&str], exit: i32, message: &str) {
    let ran = run(ws, args);
    let failure = &ran.json()["failure"];
    assert_eq!(failure["code"], "unknown_key", "{args:?}: {}", ran.stdout);
    let said = failure["message"].as_str().unwrap();
    assert!(said.ends_with(message), "{args:?}: {said}");
    assert_eq!(ran.code, exit, "{args:?}");
}

#[test]
fn a_misspelt_strategies_opens_no_staging_tenant_to_a_release() {
    let deploy = COMMANDS[0].0;
    let right = sentinel("strategies = [\"PREVIEW\"]");
    let ws = workspace(&[("platforms/sentinel.toml", &right)]);
    let ran = run(ws.path(), deploy);
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    assert!(
        ran.json()["message"]
            .as_str()
            .unwrap()
            .starts_with("Plan: 0 to create, 0 to update"),
        "{}",
        ran.stdout
    );
    assert!(!ran.stdout.contains("create or update"), "{}", ran.stdout);
    let misspelt = sentinel("strategis = [\"PREVIEW\"]");
    let ws = workspace(&[("platforms/sentinel.toml", &misspelt)]);
    refused(
        ws.path(),
        deploy,
        1,
        "platforms/sentinel.toml: tenants.0.strategis: unknown key",
    );
}

#[test]
fn every_command_that_reads_tenants_stops_on_a_misspelt_key() {
    let good = sentinel("");
    let tenant = sentinel("strategis = [\"PREVIEW\"]");
    let platform = good.replace("enabled", "enabeld");
    let plugin = "[platform]\nenabled = true\n[[tenants]]\nname = \"a\"\nmanuel = true\n";
    let promotion = "[promotion]\nenabeld = true\n";
    let sentinel_file = "platforms/sentinel.toml";
    let cases: [(&[(&str, &str)], &str); 4] = [
        (
            &[(sentinel_file, &tenant)],
            "platforms/sentinel.toml: tenants.0.strategis: unknown key",
        ),
        (
            &[(sentinel_file, &platform)],
            "platforms/sentinel.toml: platform.enabeld: unknown key",
        ),
        (
            &[(sentinel_file, &good), ("platforms/acme.toml", plugin)],
            "platforms/acme.toml: tenants.0.manuel: unknown key",
        ),
        (
            &[(sentinel_file, &good), ("deployment.toml", promotion)],
            "deployment.toml: promotion.enabeld: unknown key",
        ),
    ];
    for (files, message) in cases {
        let ws = workspace(files);
        for (args, exit) in COMMANDS {
            refused(ws.path(), args, exit, message);
        }
    }
}

#[test]
fn a_command_that_names_a_platform_stops_on_its_file_alone() {
    let off = "[platform]\nenabled = false\n[[tenants]]\nname = \"s\"\nstrategis = [\"PREVIEW\"]\n";
    let good = sentinel("");
    let ws = workspace(&[
        ("platforms/sentinel.toml", &good),
        ("platforms/splunk.toml", off),
    ]);
    let message = "platforms/splunk.toml: tenants.0.strategis: unknown key";
    refused(ws.path(), &["sync", "splunk"], 1, message);
    refused(
        ws.path(),
        &["query", "index=a", "--platform", "splunk"],
        1,
        message,
    );
    // Splunk is off, so a run on the others goes on.
    let ran = run(ws.path(), COMMANDS[0].0);
    assert_eq!(ran.code, 0, "{}", ran.stdout);
}
