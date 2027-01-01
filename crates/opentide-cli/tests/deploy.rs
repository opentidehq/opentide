//! `opentide deploy --dry-run` on the Rust command line (UC-3.1c, #896),
//! run in-process through [`opentide_cli::run`] over a workspace on disk:
//! the plan view, the frames of the rules that would fail, the tally, the
//! warnings, the closing note, the JSON document's keys and their order,
//! the progress events, the CI summary, and the refusals.
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace here is written to a fresh folder"
)]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use cli::Cli;

use opentide_cli::json::Json;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Ran {
    exit_code: i32,
    stdout: String,
    stderr: String,
}

const BAD: &str = "00000000-0000-4000-8000-0000000000b1";
const GOOD: &str = "00000000-0000-4000-8000-0000000000b2";

fn rule(uuid: &str, platform: &str, extra: &str) -> String {
    format!(
        "name: Rule {}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\ndescription: d\n\
         configurations:\n  {platform}:\n    status: STAGING\n{extra}",
        &uuid[uuid.len() - 2..]
    )
}

const SYSDIG: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
    description = \"d\"\n[tenants.setup]\nssl = true\nurl = \"https://s.example.org\"\n\
    api_token = \"$SYSDIG_TOKEN\"\npolicies = [{ id = 7 }]\n";

/// A fresh workspace: Sysdig with one tenant, a rule that compiles and one
/// that cannot (`priority: urgent`).
fn workspace() -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!(
        "opentide-cli-deploy-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&root);
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write(".opentide/configurations/platforms/sysdig.toml", SYSDIG);
    write(
        "objects/rules/bad.yaml",
        &rule(
            BAD,
            "sysdig",
            "    condition: proc.name = x\n    priority: urgent\n",
        ),
    );
    write(
        "objects/rules/good.yaml",
        &rule(GOOD, "sysdig", "    condition: proc.name = y\n"),
    );
    root
}

fn deploy(ws: &Path, args: &[&str], env: &[(&str, String)]) -> Ran {
    let ran = Cli::at(ws).envs(env).run(args);
    Ran {
        exit_code: ran.code,
        stdout: output_schema::checked_stdout(ran.stdout),
        stderr: ran.stderr,
    }
}

fn keys(document: &Json) -> Vec<String> {
    match document {
        Json::Object(members) => members.iter().map(|(key, _)| key.clone()).collect(),
        _ => Vec::new(),
    }
}

#[test]
fn a_dry_run_prints_the_plan_the_failing_rule_the_tally_and_the_note() {
    let ws = workspace();
    let ran = deploy(
        &ws,
        &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
        &[],
    );
    assert_eq!(ran.exit_code, 1, "{}{}", ran.stdout, ran.stderr);
    assert_eq!(
        ran.stdout,
        "Deploy plan · strategy PREVIEW · 1 platform, 1 tenant · dry run, nothing is sent\n\
         \n\
         sysdig · 1 tenant\n  \
           one\n    \
             ✗ would fail       Rule b1  …0000000000b1  status STAGING\n    \
             + create or adopt  Rule b2  …0000000000b2  status STAGING · by type at deploy 7\n\
         \n\
         Plan: 0 to create, 0 to update, 0 to disable, 0 to delete, 1 to create or adopt, \
         1 would fail\n\
         dry run, nothing sent\n"
    );
    // The frame names the rule's file; the unset variable is a warning, not
    // an error, on a dry run. The tally is a plan's, on stdout, though the
    // run fails.
    assert_eq!(
        ran.stderr,
        "error[compile_failed]: Sysdig cannot compile this rule: unknown priority \"URGENT\" \
         (expected EMERGENCY, ALERT, CRITICAL, ERROR, WARNING, NOTICE, INFORMATIONAL or DEBUG) \
         (tenant 'one')\n  \
         ╰─▶ objects/rules/bad.yaml\n\
         \n\
         warning: a real deploy would need $SYSDIG_TOKEN, which is unset\n"
    );
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn quiet_keeps_the_frames_and_the_tally_and_drops_the_plan_and_the_note() {
    let ws = workspace();
    let ran = deploy(
        &ws,
        &[
            "--quiet",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--all",
            "--dry-run",
        ],
        &[],
    );
    assert_eq!(ran.exit_code, 1);
    assert_eq!(
        ran.stdout,
        "Plan: 0 to create, 0 to update, 0 to disable, 0 to delete, 1 to create or adopt, \
         1 would fail\n"
    );
    assert!(
        ran.stderr.starts_with("error[compile_failed]"),
        "{}",
        ran.stderr
    );
    assert!(!ran.stderr.contains("warning:"), "{}", ran.stderr);
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn the_json_document_keeps_the_recorded_keys_and_order() {
    let ws = workspace();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--all",
            "--dry-run",
        ],
        &[("SYSDIG_TOKEN", "set".to_owned())],
    );
    assert_eq!(ran.exit_code, 1);
    let document = Json::parse(&ran.stdout).unwrap();
    assert_eq!(
        keys(&document),
        [
            "deployed",
            "dry_run",
            "plan",
            "changes",
            "diagnostics",
            "error",
            "strategies",
            "payloads",
            "tenants",
            "ok",
            "status",
            "message",
            "schema_version",
            "command",
            "duration_ms",
            "exit_code",
            "summary",
            "next_actions",
            "failure",
        ]
    );
    assert_eq!(
        document.get("error"),
        Some(&Json::str("1 rule would fail to deploy"))
    );
    let failure = document.get("failure").unwrap();
    assert_eq!(failure.get("code"), Some(&Json::str("command_failed")));
    assert_eq!(
        failure.get("message"),
        Some(&Json::str("1 rule would fail to deploy"))
    );
    assert_eq!(document.get("command"), Some(&Json::str("deploy")));
    assert_eq!(
        keys(document.get("summary").unwrap()),
        [
            "create",
            "update",
            "upsert",
            "disable",
            "delete",
            "adopt",
            "platforms",
            "tenants",
            "fail"
        ]
    );
    // Set, so no warning: no `warnings` key at all.
    assert_eq!(ran.stderr, "");
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_failed_selection_puts_error_right_after_the_message() {
    let ws = workspace();
    std::fs::create_dir_all(ws.join("objects/rules/nested")).unwrap();
    std::fs::write(
        ws.join("objects/rules/nested/deep.yaml"),
        rule("00000000-0000-4000-8000-0000000000c1", "sysdig", ""),
    )
    .unwrap();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--uuid",
            "00000000-0000-4000-8000-00000000ffff",
            "--dry-run",
        ],
        &[],
    );
    assert_eq!(ran.exit_code, 1);
    let document = Json::parse(&ran.stdout).unwrap();
    let order = keys(&document);
    let at = |key: &str| order.iter().position(|name| name == key).unwrap();
    // No warnings here: `error` comes right after `message`, before every
    // key of the envelope.
    assert!(!order.iter().any(|key| key == "warnings"), "{order:?}");
    assert_eq!(at("message") + 1, at("error"), "{order:?}");
    assert!(at("error") < at("schema_version"), "{order:?}");
    assert_eq!(document.get("scope"), Some(&Json::str("selected")));
    assert_eq!(at("scope"), 0, "{order:?}");
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_failed_plan_puts_error_right_after_the_warnings() {
    let ws = workspace();
    // A selected rule with no `name` fails the plan; an object file the
    // index cannot read is a warning on it.
    std::fs::write(
        ws.join("objects/rules/nameless.yaml"),
        "metadata:\n  uuid: 00000000-0000-4000-8000-0000000000c2\n  schema: rule::1.0\n\
         configurations:\n  sysdig:\n    status: STAGING\n    condition: proc.name = z\n",
    )
    .unwrap();
    std::fs::write(ws.join("objects/rules/broken.yaml"), "name: [unclosed\n").unwrap();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--file",
            "objects/rules/nameless.yaml",
            "--dry-run",
        ],
        &[],
    );
    assert_eq!(ran.exit_code, 1, "{}", ran.stdout);
    let document = Json::parse(&ran.stdout).unwrap();
    let order = keys(&document);
    let at = |key: &str| {
        order
            .iter()
            .position(|name| name == key)
            .unwrap_or_else(|| panic!("no {key}: {order:?}"))
    };
    assert_eq!(at("message") + 1, at("warnings"), "{order:?}");
    assert_eq!(at("warnings") + 1, at("error"), "{order:?}");
    assert!(at("error") < at("schema_version"), "{order:?}");
    assert!(at("error") < at("failure"), "{order:?}");
    assert_eq!(document.get("scope"), Some(&Json::str("selected")));
    let _ = std::fs::remove_dir_all(&ws);
}

/// A YAML file that ends inside `[` is reported on the line after its last
/// (#1659): the frame of `validate` and of `deploy` draws the last line with
/// the marker after it, with or without a final line break, while the
/// location and the `--json` position stay the parser's.
#[test]
fn a_yaml_error_past_the_last_line_is_framed_on_the_last_line() {
    for text in ["name: [\n", "name: ["] {
        let ws = workspace();
        std::fs::write(ws.join("objects/rules/broken.yaml"), text).unwrap();
        let frame = "  ╭─▶ objects/rules/broken.yaml:2:1\n  \
                       │\n\
                     1 │ name: [\n  \
                       │        ━\n";
        for args in [
            &["validate"][..],
            &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
        ] {
            let ran = deploy(&ws, args, &[("OPENTIDE_OUTPUT", "plain".to_owned())]);
            let text_out = format!("{}{}", ran.stdout, ran.stderr);
            assert!(text_out.contains(frame), "{args:?} {text:?}:\n{text_out}");
        }
        let ran = deploy(&ws, &["--json", "validate"], &[]);
        let document: serde_json::Value = serde_json::from_str(&ran.stdout).unwrap();
        let issue = document["report"]["issues"]
            .as_array()
            .unwrap()
            .iter()
            .find(|issue| issue["code"] == "yaml_parse")
            .unwrap_or_else(|| panic!("no yaml_parse: {document}"));
        assert_eq!((&issue["line"], &issue["column"]), (&2.into(), &1.into()));
        let _ = std::fs::remove_dir_all(&ws);
    }
}

/// `--json deploy --strategy RELEASE --all --dry-run` run from `cwd`.
fn release_all(cwd: &Path) -> Ran {
    deploy(
        cwd,
        &[
            "--json",
            "deploy",
            "--strategy",
            "RELEASE",
            "--all",
            "--dry-run",
        ],
        &[],
    )
}

#[test]
fn a_skipped_run_at_the_workspace_root_has_no_next_actions() {
    let ws = workspace();
    let ran = release_all(&ws);
    assert_eq!(ran.exit_code, 0, "{}", ran.stdout);
    let document = Json::parse(&ran.stdout).unwrap();
    assert_eq!(document.get("status"), Some(&Json::str("skipped")));
    assert_eq!(document.get("next_actions"), Some(&Json::Array(Vec::new())));
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_skipped_run_outside_a_workspace_names_opentide_setup() {
    // A sibling of a fresh workspace: no workspace above it.
    let ws = workspace();
    let outside = ws.with_extension("outside");
    std::fs::create_dir_all(&outside).unwrap();
    let ran = release_all(&outside);
    assert_eq!(ran.exit_code, 0, "{}", ran.stdout);
    let document = Json::parse(&ran.stdout).unwrap();
    assert_eq!(document.get("status"), Some(&Json::str("skipped")));
    let Some(Json::Array(actions)) = document.get("next_actions") else {
        panic!("no next_actions: {}", ran.stdout);
    };
    assert_eq!(actions.len(), 1, "{}", ran.stdout);
    assert_eq!(
        actions[0].get("command"),
        Some(&Json::str("opentide --json setup"))
    );
    let _ = std::fs::remove_dir_all(&ws);
    let _ = std::fs::remove_dir_all(&outside);
}

#[test]
fn progress_events_name_each_platform_compiled() {
    let ws = workspace();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--all",
            "--dry-run",
        ],
        &[("OPENTIDE_PROGRESS", "json".to_owned())],
    );
    assert_eq!(
        ran.stderr.lines().next(),
        Some(r#"{"event":"progress","step":"sysdig","done":1,"total":1}"#)
    );
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn the_gitlab_job_summary_names_the_plan() {
    let ws = workspace();
    let ran = deploy(
        &ws,
        &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
        &[
            ("GITLAB_CI", "true".to_owned()),
            ("CI_PROJECT_DIR", ws.display().to_string()),
        ],
    );
    assert_eq!(ran.exit_code, 1);
    let summary = std::fs::read_to_string(ws.join("opentide-reports/summary.md")).unwrap();
    assert!(
        summary.starts_with("### ✗ opentide deploy --dry-run\n"),
        "{summary}"
    );
    assert!(summary.contains("| `sysdig` | one | 2 |"), "{summary}");
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_typo_in_the_strategy_is_the_commands_usage_error_and_writes_no_summary() {
    let ws = workspace();
    let ran = deploy(
        &ws,
        &["--json", "deploy", "--strategy", "PREVEW", "--dry-run"],
        &[
            ("GITLAB_CI", "true".to_owned()),
            ("CI_PROJECT_DIR", ws.display().to_string()),
        ],
    );
    assert_eq!(ran.exit_code, 2);
    let document = Json::parse(&ran.stdout).unwrap();
    let failure = document.get("failure").unwrap();
    assert_eq!(
        failure.get("code"),
        Some(&Json::str("usage_invalid_choice"))
    );
    assert_eq!(failure.get("argument"), Some(&Json::str("--strategy")));
    assert_eq!(failure.get("suggestion"), Some(&Json::str("PREVIEW")));
    assert!(!ws.join("opentide-reports").exists());
    // Plain: the error, its suggestion, then the note.
    // The text modes write a CI summary when a CI provider is set: a usage
    // error writes none.
    let plain = deploy(
        &ws,
        &["deploy", "--strategy", "PREVEW", "--dry-run"],
        &[
            ("GITLAB_CI", "true".to_owned()),
            ("CI_PROJECT_DIR", ws.display().to_string()),
        ],
    );
    assert_eq!(plain.exit_code, 2);
    assert_eq!(plain.stdout, "dry run, nothing sent\n");
    assert!(!ws.join("opentide-reports/summary.md").exists());
    assert!(!ws.join("opentide-reports").exists());
    assert_eq!(
        plain.stderr,
        "error: --strategy \"PREVEW\" is not a deployable strategy. Use PREVIEW or RELEASE\n  \
         help: did you mean \"PREVIEW\"?\n"
    );
    let _ = std::fs::remove_dir_all(&ws);
}

/// An unset CI variable: `--strategy "$STRATEGY"` is no flag at all.
#[test]
fn a_strategy_that_names_none_is_the_missing_flag() {
    let ws = workspace();
    for value in ["", ",", " , "] {
        for dry_run in [&["--dry-run"][..], &[]] {
            let mut args = vec!["--json", "deploy", "--strategy", value, "--all"];
            args.extend_from_slice(dry_run);
            let ran = deploy(&ws, &args, &[]);
            assert_eq!(ran.exit_code, 2, "{args:?}: {}", ran.stdout);
            let document = Json::parse(&ran.stdout).unwrap();
            let failure = document.get("failure").unwrap();
            assert_eq!(
                failure.get("code"),
                Some(&Json::str("usage_missing_option")),
                "{args:?}"
            );
            assert_eq!(failure.get("argument"), Some(&Json::str("--strategy")));
        }
    }
    for command in [
        &["validate", "query", "--live", "--platform", "splunk"][..],
        &["drift"],
    ] {
        let mut args = command.to_vec();
        args.extend(["--strategy", ""]);
        let ran = deploy(&ws, &args, &[]);
        assert_eq!(ran.exit_code, 2, "{args:?}: {}{}", ran.stdout, ran.stderr);
        assert!(
            ran.stderr.contains("--strategy"),
            "{args:?}: {}",
            ran.stderr
        );
    }
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn all_with_a_selection_is_refused_before_the_run() {
    let ws = workspace();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--all",
            "--file",
            "x",
            "--dry-run",
        ],
        &[],
    );
    assert_eq!(ran.exit_code, 2);
    let document = Json::parse(&ran.stdout).unwrap();
    let failure = document.get("failure").unwrap();
    assert_eq!(failure.get("code"), Some(&Json::str("usage_error")));
    assert_eq!(failure.get("argument"), Some(&Json::str("--file")));
    let plain = deploy(
        &ws,
        &[
            "deploy",
            "--strategy",
            "PREVIEW",
            "--all",
            "--uuid",
            "u",
            "--dry-run",
        ],
        &[],
    );
    assert_eq!(plain.exit_code, 2);
    // Refused before the run: no plan and no closing note.
    assert_eq!(plain.stdout, "");
    assert!(
        plain
            .stderr
            .starts_with("error: --all reads every rule file")
    );
    let removed = deploy(
        &ws,
        &["--json", "deploy", "--plan", "staging", "--dry-run"],
        &[],
    );
    assert_eq!(removed.exit_code, 2);
    let failure = Json::parse(&removed.stdout).unwrap();
    let failure = failure.get("failure").unwrap();
    assert_eq!(failure.get("code"), Some(&Json::str("usage_invalid_value")));
    assert_eq!(failure.get("argument"), Some(&Json::str("--plan")));
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_deploy_without_a_platform_sends_to_the_workspaces_platforms() {
    // UC-4.4c (#834): the enabled platforms the plan reaches, here Sysdig,
    // whose unset credential refuses the run before any request.
    let ws = workspace();
    let ran = deploy(
        &ws,
        &["--json", "deploy", "--strategy", "PREVIEW", "--all"],
        &[],
    );
    assert_eq!(ran.exit_code, 1, "{}", ran.stdout);
    let document = Json::parse(&ran.stdout).unwrap();
    assert_eq!(document.get("command"), Some(&Json::str("deploy")));
    let failure = document.get("failure").unwrap();
    assert_ne!(failure.get("code"), Some(&Json::str("engine_not_ported")));
    let plan = document.get("plan").unwrap();
    assert!(plan.get("sysdig").is_some(), "{}", ran.stdout);
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_deploy_without_a_platform_that_matches_no_rule_warns_the_ci_run() {
    let ws = workspace();
    let ci = [("GITHUB_ACTIONS", "true".to_owned())];
    let plain = deploy(&ws, &["deploy", "--strategy", "RELEASE", "--all"], &ci);
    assert_eq!(plain.exit_code, 0, "{}{}", plain.stdout, plain.stderr);
    assert!(
        plain.stdout.starts_with(
            "::warning::No rule this run read has a status that maps to its strategies\n"
        ),
        "{}",
        plain.stdout
    );
    // Not in JSON mode, nor outside CI, nor with --platform.
    let json = deploy(
        &ws,
        &["--json", "deploy", "--strategy", "RELEASE", "--all"],
        &ci,
    );
    assert!(!json.stdout.contains("::warning"), "{}", json.stdout);
    let local = deploy(&ws, &["deploy", "--strategy", "RELEASE", "--all"], &[]);
    assert!(!local.stdout.contains("::warning"), "{}", local.stdout);
    let named = deploy(
        &ws,
        &[
            "deploy",
            "--strategy",
            "RELEASE",
            "--all",
            "--platform",
            "sysdig",
        ],
        &ci,
    );
    assert!(!named.stdout.contains("::warning"), "{}", named.stdout);
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_rule_without_a_status_logs_the_recorded_event_as_json_under_json() {
    let ws = workspace();
    std::fs::write(
        ws.join("objects/rules/good.yaml"),
        "name: No Status\nmetadata:\n  uuid: 00000000-0000-4000-8000-0000000000d1\n  \
         schema: rule::1.0\ndescription: d\nconfigurations:\n  sysdig:\n    condition: x\n",
    )
    .unwrap();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--all",
            "--dry-run",
        ],
        &[],
    );
    assert_eq!(ran.exit_code, 1);
    let line = Json::parse(ran.stderr.lines().next().unwrap()).unwrap();
    assert_eq!(
        keys(&line),
        [
            "detail",
            "system",
            "rule",
            "uuid",
            "event",
            "level",
            "timestamp"
        ]
    );
    assert_eq!(
        line.get("event"),
        Some(&Json::str("platform_status_missing"))
    );
    assert_eq!(line.get("system"), Some(&Json::str("sysdig")));
    // The time with its date, `2026-11-10 12:00:00`.
    assert!(
        matches!(line.get("timestamp"), Some(Json::Str(stamp)) if stamp.len() == 19 && stamp.as_bytes()[10] == b' '),
        "{line:?}"
    );
    let plain = deploy(
        &ws,
        &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
        &[],
    );
    assert!(
        plain
            .stderr
            .starts_with("error: Platform status missing · detail: Rule \"No Status\" "),
        "{}",
        plain.stderr
    );
    let _ = std::fs::remove_dir_all(&ws);
}

/// The deploy state of [`GOOD`] on Sysdig's tenant `one`: rule `41`,
/// deployed under the name *name*.
fn bind_good(ws: &Path, name: &str) {
    bind_good_as(ws, name, "");
}

/// [`bind_good`], with *extra* members in the binding (`, "tuning": true`).
fn bind_good_as(ws: &Path, name: &str, extra: &str) {
    let dir = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(format!("{GOOD}.json")),
        format!(
            "{{\"object_uuid\": \"{GOOD}\", \"platforms\": {{\"sysdig\": {{\"one\": \
             {{\"id\": \"41\", \"name\": \"{name}\", \"policies\": []{extra}}}}}}}, \
             \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
}

/// #3509: Sysdig keeps a rule's name on update, so a deploy replaces a rule
/// whose name differs from its binding's; the dry run says so, with the old
/// and the new name, and `--json` names the rule it retires; a binding
/// under the block's own name is an update.
#[test]
fn a_dry_run_shows_a_renamed_sysdig_rule_as_a_replacement() {
    let ws = workspace();
    bind_good(&ws, "Old name");
    let args = [
        "deploy",
        "--strategy",
        "PREVIEW",
        "--uuid",
        GOOD,
        "--dry-run",
    ];
    let ran = deploy(&ws, &args, &[("SYSDIG_TOKEN", "set".to_owned())]);
    assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    assert!(
        ran.stdout.contains(
            "~ replace (rename)  Rule b2  …0000000000b2  status STAGING · replaces 'Old name' \
             with 'Rule b2' · by type at deploy 7\n"
        ),
        "{}",
        ran.stdout
    );
    assert!(
        ran.stdout
            .contains("Plan: 0 to create, 1 to update, 0 to disable, 0 to delete\n"),
        "{}",
        ran.stdout
    );
    let json = deploy(
        &ws,
        &[&["--json"], &args[..]].concat(),
        &[("SYSDIG_TOKEN", "set".to_owned())],
    );
    let document = Json::parse(&json.stdout).unwrap();
    let Some(Json::Array(changes)) = document.get("changes") else {
        panic!("{}", json.stdout);
    };
    assert_eq!(changes.len(), 1, "{}", json.stdout);
    assert_eq!(changes[0].get("action"), Some(&Json::str("update")));
    assert_eq!(changes[0].get("replaces"), Some(&Json::str("41")));
    assert_eq!(
        changes[0].get("replaces_name"),
        Some(&Json::str("Old name"))
    );
    // Bound under the block's own name: an update, with no `replaces`.
    bind_good(&ws, "Rule b2");
    let ran = deploy(&ws, &args, &[("SYSDIG_TOKEN", "set".to_owned())]);
    assert!(
        ran.stdout
            .contains("~ update  Rule b2  …0000000000b2  status STAGING · by type at deploy 7\n"),
        "{}",
        ran.stdout
    );
    let json = deploy(
        &ws,
        &[&["--json"], &args[..]].concat(),
        &[("SYSDIG_TOKEN", "set".to_owned())],
    );
    let document = Json::parse(&json.stdout).unwrap();
    let Some(Json::Array(changes)) = document.get("changes") else {
        panic!("{}", json.stdout);
    };
    assert_eq!(changes[0].get("action"), Some(&Json::str("update")));
    assert_eq!(changes[0].get("replaces"), None, "{}", json.stdout);
    assert_eq!(changes[0].get("replaces_name"), None, "{}", json.stdout);
    // Bound as a tuning under the same name: the block stopped being one, so
    // the rule is replaced.
    bind_good_as(&ws, "Rule b2", ", \"tuning\": true");
    let json = deploy(
        &ws,
        &[&["--json"], &args[..]].concat(),
        &[("SYSDIG_TOKEN", "set".to_owned())],
    );
    let document = Json::parse(&json.stdout).unwrap();
    let Some(Json::Array(changes)) = document.get("changes") else {
        panic!("{}", json.stdout);
    };
    assert_eq!(
        changes[0].get("replaces"),
        Some(&Json::str("41")),
        "{}",
        json.stdout
    );
    assert_eq!(changes[0].get("replaces_name"), Some(&Json::str("Rule b2")));
    let _ = std::fs::remove_dir_all(&ws);
}

/// `--dry-run` refuses a `--change-states` file the run itself would
/// refuse, with the same code and exit 1, before it plans; a usable file
/// changes nothing in the plan.
#[test]
fn a_dry_run_refuses_a_change_states_file_the_run_would_refuse() {
    let ws = workspace();
    let states = ws.join("states.json");
    for (text, says) in [
        (None, "could not be read"),
        (
            Some(r#"{"github": {"7": "open", "7": "merged"}}"#),
            "the key `7` is written twice",
        ),
        (Some(r#"{"bitbucket": {}}"#), "`bitbucket` is not a forge"),
    ] {
        if let Some(text) = text {
            std::fs::write(&states, text).unwrap();
        }
        let ran = deploy(
            &ws,
            &[
                "--json",
                "deploy",
                "--strategy",
                "PREVIEW",
                "--all",
                "--dry-run",
                "--change-states",
                states.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(ran.exit_code, 1, "{}{}", ran.stdout, ran.stderr);
        let document: serde_json::Value = serde_json::from_str(&ran.stdout).unwrap();
        assert_eq!(
            document["failure"]["code"], "change_states_invalid",
            "{document}"
        );
        let message = document["failure"]["message"].as_str().unwrap_or_default();
        assert!(message.contains(says), "{message}");
    }
    std::fs::write(&states, r#"{"github": {"7": "merged"}}"#).unwrap();
    let with = deploy(
        &ws,
        &[
            "deploy",
            "--strategy",
            "PREVIEW",
            "--all",
            "--dry-run",
            "--change-states",
            states.to_str().unwrap(),
        ],
        &[],
    );
    let without = deploy(
        &ws,
        &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
        &[],
    );
    assert_eq!(with.exit_code, without.exit_code);
    assert_eq!(with.stdout, without.stdout);
}

/// Writes [`GOOD`]'s inflight id record on Sysdig's tenant `one`: rule
/// *id*, as pull request 41 recorded it.
fn record_good(ws: &Path, id: &str) -> PathBuf {
    let path = ws.join(format!(".opentide/inflight/deployment/{GOOD}.json"));
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(
        &path,
        format!(
            "{{\"changes\": {{\"sysdig\": {{\"one\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{GOOD}\", \"platforms\": {{\"sysdig\": {{\"one\": {{\"id\": \"{id}\", \"name\": \
             \"Rule b2\", \"policies\": []}}}}}}, \"schema\": \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    path
}

/// The `RELEASE` push that merged pull request 41: `--change-states` says
/// so (a file under *forge*), in GitHub Actions on a push.
fn merged_push_dry_run(ws: &Path, forge: &Path, extra: &[&str]) -> Ran {
    let states = forge.join("states.json");
    std::fs::write(&states, r#"{"github": {"41": "merged"}}"#).unwrap();
    let mut args = vec![
        "--json",
        "deploy",
        "--strategy",
        "PREVIEW",
        "--strategy",
        "RELEASE",
        "--uuid",
        GOOD,
        "--dry-run",
        "--change-states",
        states.to_str().unwrap(),
    ];
    args.extend_from_slice(extra);
    deploy(
        ws,
        &args,
        &[
            ("SYSDIG_TOKEN", "set".to_owned()),
            ("GITHUB_ACTIONS", "true".to_owned()),
            ("GITHUB_EVENT_NAME", "push".to_owned()),
        ],
    )
}

/// Every file under *ws*, with its bytes.
fn files_of(ws: &Path) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    let mut files = std::collections::BTreeMap::new();
    let mut folders = vec![ws.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                folders.push(path);
            } else {
                files.insert(path.clone(), std::fs::read(&path).unwrap());
            }
        }
    }
    files
}

/// The action the dry run's `--json` plans for [`GOOD`].
fn good_action(ran: &Ran) -> String {
    let document = Json::parse(&ran.stdout).unwrap();
    let changes = document.get("changes").and_then(Json::as_array).unwrap();
    let good: Vec<&Json> = changes
        .iter()
        .filter(|change| change.get("uuid").and_then(Json::as_str) == Some(GOOD))
        .collect();
    assert_eq!(good.len(), 1, "{}", ran.stdout);
    good[0]
        .get("action")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned()
}

/// #4359: a `RELEASE` push's dry run folds the inflight records as the
/// push's deploy will, in memory: the rule a merged pull request created is
/// planned as the `update` the deploy makes, not an `adopt`, and nothing
/// under the workspace is written.
#[test]
fn a_release_push_dry_run_plans_from_the_folded_records_and_writes_nothing() {
    let ws = workspace();
    record_good(&ws, "52");
    let before = files_of(&ws);
    let forge = tempfile::tempdir().unwrap();
    let ran = merged_push_dry_run(&ws, forge.path(), &[]);
    assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    assert_eq!(good_action(&ran), "update", "{}", ran.stdout);
    assert!(
        !ran.stdout.contains("inflight_fold_failed"),
        "{}",
        ran.stdout
    );
    assert_eq!(files_of(&ws), before);
    let _ = std::fs::remove_dir_all(&ws);
}

/// The fold moves only what a merged change recorded: a change still open
/// leaves the record to its pull request, and the dry run plans the
/// `adopt` production makes.
#[test]
fn a_release_push_dry_run_leaves_an_open_change_record_unfolded() {
    let ws = workspace();
    record_good(&ws, "52");
    let forge = tempfile::tempdir().unwrap();
    let states = forge.path().join("open.json");
    std::fs::write(&states, r#"{"github": {"41": "open"}}"#).unwrap();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--uuid",
            GOOD,
            "--dry-run",
            "--change-states",
            states.to_str().unwrap(),
        ],
        &[
            ("SYSDIG_TOKEN", "set".to_owned()),
            ("GITHUB_ACTIONS", "true".to_owned()),
            ("GITHUB_EVENT_NAME", "push".to_owned()),
        ],
    );
    assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    assert_eq!(good_action(&ran), "adopt", "{}", ran.stdout);
    let _ = std::fs::remove_dir_all(&ws);
}

/// Only a `RELEASE` run on a push folds, as only it does in the deploy: the
/// same dry run outside a push plans the `adopt`.
#[test]
fn a_dry_run_that_is_no_release_push_folds_nothing() {
    let ws = workspace();
    record_good(&ws, "52");
    let forge = tempfile::tempdir().unwrap();
    let states = forge.path().join("states.json");
    std::fs::write(&states, r#"{"github": {"41": "merged"}}"#).unwrap();
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--uuid",
            GOOD,
            "--dry-run",
            "--change-states",
            states.to_str().unwrap(),
        ],
        &[("SYSDIG_TOKEN", "set".to_owned())],
    );
    assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    assert_eq!(good_action(&ran), "adopt", "{}", ran.stdout);
    let _ = std::fs::remove_dir_all(&ws);
}

/// A record the fold cannot fold fails the dry run as it fails the push's
/// deploy: a rule's own record fails that rule's preview with
/// `inflight_fold_failed`; a name-keyed record, which no rule plans from,
/// fails a plan that otherwise passes. Both are listed under
/// `inflight_fold_failed`, and nothing is written.
#[test]
fn a_record_the_dry_run_cannot_fold_fails_it_as_it_fails_the_deploy() {
    let forge = tempfile::tempdir().unwrap();
    // A name-keyed record alone: the plan passes, the run fails.
    let ws = workspace();
    let named = ws.join(".opentide/inflight/sysdig-falco/one.json");
    std::fs::create_dir_all(named.parent().unwrap()).unwrap();
    std::fs::write(&named, "{}").unwrap();
    let before = files_of(&ws);
    let ran = merged_push_dry_run(&ws, forge.path(), &[]);
    assert_eq!(ran.exit_code, 1, "{}{}", ran.stdout, ran.stderr);
    let document = Json::parse(&ran.stdout).unwrap();
    assert_eq!(good_action(&ran), "adopt", "{}", ran.stdout);
    let failure = document.get("failure").unwrap();
    assert_eq!(
        failure.get("code").and_then(Json::as_str),
        Some("inflight_fold_failed"),
        "{}",
        ran.stdout
    );
    let error = document.get("error").and_then(Json::as_str).unwrap();
    assert!(
        error.contains("fix or remove .opentide/inflight/sysdig-falco/one.json"),
        "{error}"
    );
    let failed = document
        .get("inflight_fold_failed")
        .and_then(Json::as_array)
        .unwrap();
    assert_eq!(failed.len(), 1, "{}", ran.stdout);
    assert_eq!(
        failed[0].get("record").and_then(Json::as_str),
        Some(".opentide/inflight/sysdig-falco/one.json")
    );
    assert_eq!(files_of(&ws), before);
    let _ = std::fs::remove_dir_all(&ws);
    // The rule's own record: its preview fails, with the code.
    let ws = workspace();
    let record = ws.join(format!(".opentide/inflight/deployment/{GOOD}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(&record, "{}").unwrap();
    let before = files_of(&ws);
    let ran = merged_push_dry_run(&ws, forge.path(), &[]);
    assert_eq!(ran.exit_code, 1, "{}{}", ran.stdout, ran.stderr);
    let document = Json::parse(&ran.stdout).unwrap();
    let payloads = document
        .get("payloads")
        .and_then(|payloads| payloads.get("sysdig"))
        .and_then(Json::as_array)
        .unwrap();
    assert_eq!(
        payloads[0].get("code").and_then(Json::as_str),
        Some("inflight_fold_failed"),
        "{}",
        ran.stdout
    );
    let failed = document
        .get("inflight_fold_failed")
        .and_then(Json::as_array)
        .unwrap();
    assert_eq!(
        failed[0].get("object_uuid").and_then(Json::as_str),
        Some(GOOD)
    );
    assert_eq!(files_of(&ws), before);
    let _ = std::fs::remove_dir_all(&ws);
}

/// Two `[[tenants]]` of one name stop a deploy before any request: it sent
/// everything to the first and reported one tenant (#4684).
#[test]
fn a_deploy_with_two_tenants_of_one_name_sends_nothing() {
    for (first, second, code) in [
        ("lab", "lab", "tenant_duplicate_name"),
        ("prod", "lab ", "tenant_name_padded"),
    ] {
        let ws = workspace();
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let tenant = |name: &str| {
            format!(
                "[[tenants]]\nname = \"{name}\"\n[tenants.setup]\nssl = false\nurl = \"{url}\"\n\
                 api_token = \"$SYSDIG_TOKEN\"\npolicies = [{{ id = 7 }}]\n"
            )
        };
        std::fs::write(
            ws.join(".opentide/configurations/platforms/sysdig.toml"),
            format!(
                "[platform]\nenabled = true\n{}{}",
                tenant(first),
                tenant(second)
            ),
        )
        .unwrap();
        std::fs::remove_file(ws.join("objects/rules/bad.yaml")).unwrap();
        let ran = deploy(
            &ws,
            &["--json", "deploy", "--strategy", "PREVIEW", "--all"],
            &[("SYSDIG_TOKEN", "t".to_owned())],
        );
        assert_ne!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
        assert!(ran.stdout.contains(code), "{}{}", ran.stdout, ran.stderr);
        assert_eq!(
            listener.accept().map(|_| ()).map_err(|error| error.kind()),
            Err(std::io::ErrorKind::WouldBlock),
            "a request was sent: {}{}",
            ran.stdout,
            ran.stderr
        );
    }
}

/// `--prune` retires rules only in a whole `RELEASE` run: another strategy,
/// or a selection, is a usage error and nothing is planned.
#[test]
fn a_dry_run_refuses_prune_outside_a_whole_release_run() {
    let ws = workspace();
    for (args, says) in [
        (
            &["--strategy", "PREVIEW", "--all"][..],
            "only a --strategy RELEASE run does",
        ),
        (
            &["--strategy", "RELEASE", "--uuid", GOOD][..],
            "name rules that exist",
        ),
    ] {
        let ran = deploy(
            &ws,
            &[&["--json", "deploy", "--dry-run", "--prune"], args].concat(),
            &[],
        );
        assert_eq!(ran.exit_code, 2, "{}{}", ran.stdout, ran.stderr);
        let document: serde_json::Value = serde_json::from_str(&ran.stdout).unwrap();
        assert_eq!(document["failure"]["argument"], "--prune", "{document}");
        let message = document["failure"]["message"].as_str().unwrap_or_default();
        assert!(message.contains(says), "{message}");
        assert_eq!(document.get("changes"), None, "{document}");
    }
    let _ = std::fs::remove_dir_all(&ws);
}

/// Runs git in `ws`, with no configuration of the host's.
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

/// The variables of a GitHub Actions push to the default branch of `ws`.
fn push_to_main(ws: &Path) -> Vec<(&'static str, String)> {
    vec![
        ("GITHUB_ACTIONS", "true".to_owned()),
        ("GITHUB_EVENT_NAME", "push".to_owned()),
        ("GITHUB_REF", "refs/heads/main".to_owned()),
        ("OPENTIDE_DEFAULT_BRANCH", "main".to_owned()),
        ("GITHUB_SHA", "HEAD".to_owned()),
        ("GITHUB_WORKSPACE", ws.display().to_string()),
        ("SYSDIG_TOKEN", "set".to_owned()),
    ]
}

/// `--json deploy --strategy RELEASE --dry-run` of the changes of a push.
fn release_push(ws: &Path, env: &[(&str, String)]) -> (i32, serde_json::Value) {
    let ran = deploy(
        ws,
        &["--json", "deploy", "--strategy", "RELEASE", "--dry-run"],
        env,
    );
    let document = serde_json::from_str(&ran.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}{}", ran.stdout, ran.stderr));
    (ran.exit_code, document)
}

/// With `OPENTIDE_DEBUG` the push's deploy promotes every rule file, so the
/// dry run also plans the promoted rule the push did not change.
#[test]
fn a_debug_push_dry_run_also_plans_the_promoted_rules_the_push_did_not_change() {
    let ws = workspace();
    std::fs::remove_file(ws.join("objects/rules/bad.yaml")).unwrap();
    git(&ws, &["init", "-q"]);
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "base"]);
    std::fs::write(
        ws.join("objects/rules/new.yaml"),
        rule(BAD, "sysdig", "    condition: proc.name = z\n"),
    )
    .unwrap();
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "a new rule"]);
    let planned = |env: &[(&str, String)]| {
        let (code, document) = release_push(&ws, env);
        assert_eq!(code, 0, "{document}");
        let mut uuids: Vec<String> = document["changes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|change| change["uuid"].as_str().unwrap().to_owned())
            .collect();
        uuids.sort();
        uuids
    };
    let mut env = push_to_main(&ws);
    assert_eq!(planned(&env), [BAD]);
    env.push(("OPENTIDE_DEBUG", "1".to_owned()));
    assert_eq!(planned(&env), [BAD, GOOD]);
    let _ = std::fs::remove_dir_all(&ws);
}

/// A push whose branch the job does not say promotes nothing, and the dry
/// run says why.
#[test]
fn a_push_dry_run_warns_that_it_cannot_tell_the_branch_to_promote_on() {
    let ws = workspace();
    std::fs::remove_file(ws.join("objects/rules/bad.yaml")).unwrap();
    git(&ws, &["init", "-q"]);
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "base"]);
    let mut env = push_to_main(&ws);
    env.retain(|(name, _)| *name != "GITHUB_REF");
    let (_, document) = release_push(&ws, &env);
    let first = document["warnings"][0].as_str().unwrap_or_default();
    assert!(
        first.starts_with("status promotion skipped: the branch this push is to"),
        "{document}"
    );
    let _ = std::fs::remove_dir_all(&ws);
}

/// A push dry run outside a git repository fails on the changes it cannot
/// read, in the plan's own words: the promotion preview says nothing.
#[test]
fn a_push_dry_run_that_cannot_read_the_changes_fails_as_the_plan_does() {
    let ws = workspace();
    let (code, document) = release_push(&ws, &push_to_main(&ws));
    assert_eq!(code, 1, "{document}");
    let message = document["message"].as_str().unwrap_or_default();
    assert!(message.contains("git"), "{document}");
    assert!(
        !document.to_string().contains("status promotion"),
        "{document}"
    );
    let _ = std::fs::remove_dir_all(&ws);
}

/// Carbon Black Cloud cannot retire a deleted rule: the plan's row says so.
#[test]
fn a_prune_dry_run_says_why_carbon_black_keeps_a_deleted_rule() {
    let ws = workspace();
    std::fs::remove_file(ws.join(".opentide/configurations/platforms/sysdig.toml")).unwrap();
    std::fs::remove_file(ws.join("objects/rules/bad.yaml")).unwrap();
    std::fs::remove_file(ws.join("objects/rules/good.yaml")).unwrap();
    std::fs::write(
        ws.join(".opentide/configurations/platforms/carbon_black_cloud.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
         strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nssl = true\n\
         url = \"https://cbc.invalid\"\norg_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\n\
         watchlist = \"opentide\"\n",
    )
    .unwrap();
    std::fs::write(
        ws.join("objects/rules/gone.yaml"),
        rule(GOOD, "carbon_black_cloud", "    query: process_name:a\n")
            .replace("STAGING", "PRODUCTION"),
    )
    .unwrap();
    git(&ws, &["init", "-q"]);
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "base"]);
    git(&ws, &["rm", "-q", "objects/rules/gone.yaml"]);
    git(&ws, &["commit", "-q", "-m", "delete"]);
    let ran = deploy(
        &ws,
        &[
            "--json",
            "deploy",
            "--strategy",
            "RELEASE",
            "--prune",
            "--dry-run",
        ],
        &[("CBC_TOKEN", "set".to_owned())],
    );
    let document: serde_json::Value = serde_json::from_str(&ran.stdout).unwrap();
    let changes = document["changes"].as_array().unwrap();
    assert_eq!(changes.len(), 1, "{document}");
    assert_eq!(
        changes[0]["reason"],
        opentide_cli::commands::deploy_retire::CARBON_BLACK_UNSUPPORTED,
        "{document}"
    );
    let _ = std::fs::remove_dir_all(&ws);
}
