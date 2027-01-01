//! `opentide backtest`'s selection, routing and `--plan`, through the command
//! (#3647): which rules a run looks at (`--changed` against a git diff,
//! `--all`, `--file`, `--uuid`), where each is measured (the tenants its
//! release reaches, `--as-deployed`, `--tenant`, retired, inert, unrouted),
//! the window, the usage errors and the exit codes. No tenant is asked: a
//! plan reads none. What the executor does with a tenant is added with it.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use cli::Cli;
use isolate::git;

use std::path::{Path, PathBuf};

use opentide_cli::commands::backtest::{Args, Context, Scope, run};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;

/// 2026-12-04 05:00 UTC: the window ends at that day's midnight.
const NOW: &str = "2026-12-04T05:00:00Z";

const SENTINEL: &str = r#"[platform]
enabled = true
name = "Microsoft Sentinel"

[[tenants]]
name = "prod"
strategies = ["RELEASE"]
[tenants.setup]
resource_group = "soc-rg"
workspace_name = "soc"
workspace_id = "11111111-2222-4333-8444-555555555555"
azure_tenant_id = "contoso-tenant-id"
azure_subscription_id = "sub-0001"
azure_client_id = "opentide-app-id"
azure_client_secret = "$AZURE_CLIENT_SECRET"

[[tenants]]
name = "lab"
strategies = ["PREVIEW"]
[tenants.setup]
resource_group = "lab-rg"
workspace_name = "lab"
workspace_id = "11111111-2222-4333-8444-555555555556"
azure_tenant_id = "contoso-tenant-id"
azure_subscription_id = "sub-0001"
azure_client_id = "opentide-app-id"
azure_client_secret = "$AZURE_CLIENT_SECRET"

[[tenants]]
name = "both"
[tenants.setup]
resource_group = "both-rg"
workspace_name = "both"
workspace_id = "11111111-2222-4333-8444-555555555557"
azure_tenant_id = "contoso-tenant-id"
azure_subscription_id = "sub-0001"
azure_client_id = "opentide-app-id"
azure_client_secret = "$AZURE_CLIENT_SECRET"

[[tenants]]
name = "reserved"
manual = true
[tenants.setup]
resource_group = "reserved-rg"
workspace_name = "reserved"
workspace_id = "11111111-2222-4333-8444-555555555558"
azure_tenant_id = "contoso-tenant-id"
azure_subscription_id = "sub-0001"
azure_client_id = "opentide-app-id"
azure_client_secret = "$AZURE_CLIENT_SECRET"
"#;

const SPLUNK: &str = r#"[platform]
enabled = true
name = "Splunk Enterprise"

[[tenants]]
name = "soc"
strategies = ["RELEASE"]
[tenants.setup]
url = "splunk.invalid"
port = 8089
app = "search"
token = "$SPLUNK_TOKEN"
"#;

/// The statuses of the bundled `deployment.toml` that the tests use, and one
/// that maps to `UNIVERSAL`: a workspace's list replaces the bundled one.
const UNIVERSAL: &str = r#"[[statuses]]
name = "DESIGN"
description = "DESIGN"
strategy = "INERT"

[[statuses]]
name = "DEVELOPMENT"
description = "DEVELOPMENT"
strategy = "PREVIEW"

[[statuses]]
name = "STAGING"
description = "STAGING"
strategy = "PREVIEW"

[[statuses]]
name = "PRODUCTION"
description = "PRODUCTION"
strategy = "RELEASE"

[[statuses]]
name = "DISABLED"
description = "DISABLED"
strategy = "DISABLEMENT"

[[statuses]]
name = "REMOVED"
description = "REMOVED"
strategy = "DELETION"

[[statuses]]
name = "EVERYWHERE"
description = "EVERYWHERE"
strategy = "UNIVERSAL"
"#;

fn sentinel_block(status: &str, extra: &str) -> String {
    format!(
        "  sentinel:\n    status: {status}\n{extra}    query: |\n      SecurityEvent\n      | where EventID == 4688\n    scheduling:\n      frequency: PT1H\n      lookback: PT2H\n    alert:\n      title: A rule\n    grouping:\n      event: SingleAlert\n      alert:\n        enabled: false\n"
    )
}

fn splunk_block(status: &str) -> String {
    format!(
        "  splunk:\n    status: {status}\n    query: index=main EventCode=4688 | stats count by host\n    scheduling:\n      schedule:\n        cron: '*/15 * * * *'\n      timerange:\n        lookback: 1h\n    trigger:\n      type: once\n"
    )
}

/// The text of a rule file: uuid `00000000-0000-4000-8047-<n>` and `blocks`
/// under `configurations`.
fn rule(n: u32, blocks: &str) -> String {
    format!(
        "name: Rule {n}\nmetadata:\n  uuid: {}\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule {n}.\nresponse:\n  alert_severity: High\nconfigurations:\n{blocks}",
        uuid(n)
    )
}

fn uuid(n: u32) -> String {
    format!("00000000-0000-4000-8047-{n:012}")
}

fn write(ws: &Path, path: &str, text: &str) {
    let file = ws.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// A workspace with Sentinel (`prod` takes RELEASE, `lab` PREVIEW, `both`
/// either, `reserved` is manual) and Splunk (`soc`), and `rules`.
fn workspace(rules: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    write(
        ws,
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    write(ws, ".opentide/configurations/platforms/splunk.toml", SPLUNK);
    write(ws, ".opentide/configurations/deployment.toml", UNIVERSAL);
    for (name, text) in rules {
        write(ws, &format!("objects/rules/{name}.yaml"), text);
    }
    dir
}

/// Commits the workspace as it is, then `change` it and commits that.
fn pushed(ws: &Path, change: impl FnOnce(&Path)) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "base"]);
    change(ws);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "push"]);
}

fn plan(ws: &Path, args: &Args) -> opentide_cli::commands::Report {
    let args = Args {
        plan: true,
        ..args.clone()
    };
    run_at(ws, &args, NOW)
}

fn run_at(ws: &Path, args: &Args, now: &str) -> opentide_cli::commands::Report {
    let env = Env::from_pairs::<&str, &str>([]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    run(
        args,
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: now.parse().unwrap(),
        },
    )
}

fn all() -> Args {
    Args {
        all: true,
        ..Args::default()
    }
}

fn changed() -> Args {
    Args {
        changed: true,
        ..Args::default()
    }
}

fn list<'a>(report: &'a opentide_cli::commands::Report, key: &str) -> &'a [Json] {
    report.outcome.data[key].as_array().unwrap()
}

fn text<'a>(row: &'a Json, key: &str) -> &'a str {
    row.get(key).and_then(Json::as_str).unwrap_or_default()
}

/// `(rule number, platform, tenant, disposition)` of each entry.
fn entries(report: &opentide_cli::commands::Report) -> Vec<(u32, String, String, String)> {
    list(report, "entries")
        .iter()
        .map(|row| {
            let uuid = text(row.get("rule").unwrap(), "uuid");
            (
                uuid.rsplit('-').next().unwrap().parse().unwrap(),
                text(row, "platform").to_owned(),
                text(row, "tenant").to_owned(),
                text(row, "disposition").to_owned(),
            )
        })
        .collect()
}

fn entry(n: u32, platform: &str, tenant: &str, disposition: &str) -> (u32, String, String, String) {
    (n, platform.into(), tenant.into(), disposition.into())
}

fn failure_code(report: &opentide_cli::commands::Report) -> &str {
    &report.outcome.failure.as_ref().unwrap().code
}

// ---- routing -------------------------------------------------------------

/// A rule in a PREVIEW status (DEVELOPMENT) is measured as released: on the
/// tenants a RELEASE deploy reaches (`prod`, `both`), not on `lab`, which takes
/// PREVIEW alone.
#[test]
fn a_preview_status_is_measured_where_its_release_deploys() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("DEVELOPMENT", "")))]);
    let report = plan(ws.path(), &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        entries(&report),
        vec![
            entry(1, "sentinel", "prod", "measure"),
            entry(1, "sentinel", "both", "measure"),
        ]
    );
    let first = &list(&report, "entries")[0];
    assert_eq!(text(first, "status"), "DEVELOPMENT");
    assert_eq!(text(first, "strategy"), "PREVIEW");
    assert_eq!(text(first, "reached_as"), "RELEASE");
}

#[test]
fn a_release_status_is_measured_where_it_deploys() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let report = plan(ws.path(), &all());
    assert_eq!(
        entries(&report),
        vec![
            entry(1, "sentinel", "prod", "measure"),
            entry(1, "sentinel", "both", "measure"),
        ]
    );
    assert_eq!(text(&list(&report, "entries")[0], "strategy"), "RELEASE");
}

/// A status that maps to `UNIVERSAL` is deployed by every run, and measured
/// as released like any other.
#[test]
fn a_universal_status_is_measured_as_released() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("EVERYWHERE", "")))]);
    let report = plan(ws.path(), &all());
    assert_eq!(
        entries(&report),
        vec![
            entry(1, "sentinel", "prod", "measure"),
            entry(1, "sentinel", "both", "measure"),
        ]
    );
    assert_eq!(text(&list(&report, "entries")[0], "strategy"), "UNIVERSAL");
}

/// `INERT` produces no result at all: it is listed, and no entry is.
#[test]
fn an_inert_status_has_no_entry() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("DESIGN", "")))]);
    let report = plan(ws.path(), &all());
    assert_eq!(entries(&report), vec![]);
    assert_eq!(list(&report, "inert").len(), 1);
    assert_eq!(text(&list(&report, "inert")[0], "status"), "DESIGN");
    assert_eq!(list(&report, "unrouted").len(), 0);
}

/// `DISABLEMENT` and `DELETION` are retired: `skipped` with the reason
/// `retired`, on every tenant any run would reach, whatever strategy it takes.
#[test]
fn disablement_and_deletion_are_retired() {
    for status in ["DISABLED", "REMOVED"] {
        let ws = workspace(&[("a", rule(1, &sentinel_block(status, "")))]);
        let report = plan(ws.path(), &all());
        assert_eq!(
            entries(&report),
            vec![
                entry(1, "sentinel", "prod", "retired"),
                entry(1, "sentinel", "lab", "retired"),
                entry(1, "sentinel", "both", "retired"),
            ],
            "{status}"
        );
        assert_eq!(text(&list(&report, "entries")[0], "reason"), "retired");
    }
}

/// `--as-deployed` measures where and as the rule's own status deploys it: a
/// PREVIEW rule goes to the tenants that take PREVIEW, a RELEASE rule to the
/// ones that take RELEASE.
#[test]
fn as_deployed_uses_the_rules_own_status() {
    let ws = workspace(&[
        ("a", rule(1, &sentinel_block("DEVELOPMENT", ""))),
        ("b", rule(2, &sentinel_block("PRODUCTION", ""))),
    ]);
    let args = Args {
        as_deployed: true,
        ..all()
    };
    let report = plan(ws.path(), &args);
    assert_eq!(
        entries(&report),
        vec![
            entry(1, "sentinel", "lab", "measure"),
            entry(1, "sentinel", "both", "measure"),
            entry(2, "sentinel", "prod", "measure"),
            entry(2, "sentinel", "both", "measure"),
        ]
    );
    assert_eq!(text(&list(&report, "entries")[0], "reached_as"), "PREVIEW");
}

/// A `manual` tenant is reached only by a rule that lists it: the rule that
/// names no tenant goes to the two that are not manual, the one that lists
/// `reserved` goes there alone.
#[test]
fn a_manual_tenant_is_reached_only_when_listed() {
    let ws = workspace(&[
        ("a", rule(1, &sentinel_block("PRODUCTION", ""))),
        (
            "b",
            rule(
                2,
                &sentinel_block("PRODUCTION", "    tenants: [reserved]\n"),
            ),
        ),
    ]);
    assert_eq!(
        entries(&plan(ws.path(), &all())),
        vec![
            entry(1, "sentinel", "prod", "measure"),
            entry(1, "sentinel", "both", "measure"),
            entry(2, "sentinel", "reserved", "measure"),
        ]
    );
}

/// A block that lists a tenant the deploy does not reach says why.
#[test]
fn a_rule_with_no_tenant_says_why() {
    let ws = workspace(&[(
        "a",
        rule(1, &sentinel_block("PRODUCTION", "    tenants: [emea]\n")),
    )]);
    let report = plan(ws.path(), &all());
    assert_eq!(entries(&report), vec![]);
    let unrouted = list(&report, "unrouted");
    assert_eq!(unrouted.len(), 1);
    assert_eq!(
        text(&unrouted[0], "reason"),
        "not sent: its tenants list names no sentinel tenant that takes its status PRODUCTION \
         (RELEASE strategy)"
    );
    assert_eq!(text(&unrouted[0], "platform"), "sentinel");
}

/// A status `deployment.toml` does not define reaches nothing, in the
/// deploy's words.
#[test]
fn an_unknown_status_is_unrouted() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("NOWHERE", "")))]);
    let report = plan(ws.path(), &all());
    assert_eq!(entries(&report), vec![]);
    assert!(
        text(&list(&report, "unrouted")[0], "reason")
            .starts_with("Status \"NOWHERE\" is not defined"),
        "{:?}",
        list(&report, "unrouted")[0]
    );
}

/// A rule with two platform blocks is routed block by block.
#[test]
fn a_rule_with_two_platform_blocks_is_routed_per_block() {
    let blocks = format!(
        "{}{}",
        sentinel_block("PRODUCTION", ""),
        splunk_block("DISABLED")
    );
    let ws = workspace(&[("a", rule(1, &blocks))]);
    let report = plan(ws.path(), &all());
    assert_eq!(
        entries(&report),
        vec![
            entry(1, "sentinel", "prod", "measure"),
            entry(1, "sentinel", "both", "measure"),
            entry(1, "splunk", "soc", "retired"),
        ]
    );
}

/// `--platform` keeps the blocks of those platforms.
#[test]
fn a_platform_narrows_the_blocks() {
    let blocks = format!(
        "{}{}",
        sentinel_block("PRODUCTION", ""),
        splunk_block("PRODUCTION")
    );
    let ws = workspace(&[("a", rule(1, &blocks))]);
    let args = Args {
        platforms: vec!["splunk".into()],
        ..all()
    };
    assert_eq!(
        entries(&plan(ws.path(), &args)),
        vec![entry(1, "splunk", "soc", "measure")]
    );
}

/// `--tenant` narrows the tenants and never adds one: `lab` is not reached by
/// a rule measured as released, so naming it leaves nothing.
#[test]
fn a_tenant_narrows_and_never_adds() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let narrowed = Args {
        tenants: vec!["both".into()],
        ..all()
    };
    assert_eq!(
        entries(&plan(ws.path(), &narrowed)),
        vec![entry(1, "sentinel", "both", "measure")]
    );
    let never_added = Args {
        tenants: vec!["lab".into()],
        ..all()
    };
    assert_eq!(entries(&plan(ws.path(), &never_added)), vec![]);
}

// ---- extraction ----------------------------------------------------------

/// The schedule and alert model come from the block as the tenant gets it.
#[test]
fn the_plan_holds_the_schedule_the_block_extracts_to() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let report = plan(ws.path(), &all());
    let first = &list(&report, "entries")[0];
    let schedule = first.get("schedule").unwrap();
    assert_eq!(text(schedule, "every"), "1h");
    assert_eq!(text(schedule, "lookback"), "2h");
    assert_eq!(text(schedule, "delay"), "5m");
    assert_eq!(text(schedule, "clock"), "event");
    assert_eq!(schedule.get("streaming"), Some(&Json::Bool(false)));
    assert_eq!(text(first.get("alert_model").unwrap(), "unit"), "per_run");
}

/// The plan's text says once, under the entry, why a cut read of a rule with
/// a `<`, `<=`, `==` or `!=` trigger is no bound; a `>` rule gets no note.
#[test]
fn the_plan_says_a_cut_read_is_no_bound_under_a_non_monotone_trigger() {
    let trigger =
        |operator: &str| format!("    trigger:\n      operator: {operator}\n      threshold: 3\n");
    let text_of = |operator: &str| {
        let ws = workspace(&[(
            "a",
            rule(1, &sentinel_block("PRODUCTION", &trigger(operator))),
        )]);
        let report = plan(ws.path(), &all());
        report
            .body
            .iter()
            .filter_map(|block| match block {
                opentide_cli::commands::Block::Lines(lines) => Some(lines),
                _ => None,
            })
            .flatten()
            .map(opentide_cli::render::text::Text::as_plain)
            .collect::<Vec<_>>()
    };
    // Two tenants reach the rule: each entry has its note under it.
    for operator in ["LessThan", "Equal", "NotEqual"] {
        let lines = text_of(operator);
        assert_eq!(lines.len(), 4, "{operator}: {lines:?}");
        for note in [&lines[1], &lines[3]] {
            assert!(
                note.contains("a cut read is no bound under this"),
                "{operator}: {lines:?}"
            );
            assert!(note.contains("incomplete, never over"), "{lines:?}");
        }
    }
    let lines = text_of("GreaterThan");
    assert_eq!(lines.len(), 2, "{lines:?}");
    assert!(
        lines.iter().all(|line| !line.contains("a cut read")),
        "{lines:?}"
    );
}

/// A rule type with no backtest is `unsupported` with the reason, never a
/// fake schedule: a Splunk finding-based (risk) detection.
#[test]
fn a_rule_the_platform_cannot_backtest_is_unsupported() {
    let ws = workspace(&[(
        "a",
        rule(
            1,
            "  splunk:\n    status: PRODUCTION\n    query: index=risk | stats sum(risk_score) by risk_object\n    scheduling:\n      schedule:\n        cron: '*/15 * * * *'\n      timerange:\n        lookback: 1h\n    trigger:\n      type: once\n",
        ),
    )]);
    let report = plan(ws.path(), &all());
    let row = &list(&report, "entries")[0];
    assert_eq!(text(row, "disposition"), "unsupported");
    assert_eq!(
        text(row, "reason"),
        "a Splunk finding-based (risk) detection is built on other rules' alerts, which a \
         backtest does not replay (specs/backtest.md, Scope)"
    );
    assert_eq!(row.get("schedule"), None);
    assert_eq!(report.outcome.summary["unsupported"], Json::Int(1));
}

// ---- selection -----------------------------------------------------------

#[test]
fn file_and_uuid_name_rules() {
    let ws = workspace(&[
        ("a", rule(1, &sentinel_block("PRODUCTION", ""))),
        ("b", rule(2, &sentinel_block("PRODUCTION", ""))),
        ("c", rule(3, &sentinel_block("PRODUCTION", ""))),
    ]);
    let by_file = Args {
        files: vec!["objects/rules/b.yaml".into()],
        ..Args::default()
    };
    let rules: Vec<u32> = entries(&plan(ws.path(), &by_file))
        .into_iter()
        .map(|row| row.0)
        .collect();
    assert_eq!(rules, vec![2, 2]);
    let by_uuid = Args {
        uuids: vec![uuid(3), uuid(1)],
        ..Args::default()
    };
    let mut rules: Vec<u32> = entries(&plan(ws.path(), &by_uuid))
        .into_iter()
        .map(|row| row.0)
        .collect();
    rules.dedup();
    assert_eq!(rules, vec![1, 3], "in path order, once each");
}

#[test]
fn a_name_that_matches_no_rule_is_a_usage_error() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let args = Args {
        uuids: vec![uuid(9)],
        ..Args::default()
    };
    let report = plan(ws.path(), &args);
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        format!("No rule matches {}", uuid(9))
    );
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().argument.as_deref(),
        Some("--uuid")
    );
    let by_file = Args {
        files: vec!["objects/rules/missing.yaml".into()],
        ..Args::default()
    };
    let report = plan(ws.path(), &by_file);
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().argument.as_deref(),
        Some("--file")
    );
}

/// `--changed` looks at the files the last commit touched, each with its
/// state: an added file, an edited one and a deleted one (retired, on the
/// tenants its base blocks reach).
#[test]
fn changed_reads_added_modified_and_deleted_files() {
    let ws = workspace(&[
        ("kept", rule(1, &sentinel_block("PRODUCTION", ""))),
        ("edited", rule(2, &sentinel_block("PRODUCTION", ""))),
        ("deleted", rule(3, &splunk_block("PRODUCTION"))),
    ]);
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/edited.yaml",
            &rule(2, &sentinel_block("PRODUCTION", "")).replace("Rule 2.", "Rule 2, reworded."),
        );
        write(
            ws,
            "objects/rules/added.yaml",
            &rule(4, &splunk_block("PRODUCTION")),
        );
        std::fs::remove_file(ws.join("objects/rules/deleted.yaml")).unwrap();
        write(ws, "README.md", "not a rule\n");
    });
    let report = plan(ws.path(), &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        entries(&report),
        vec![
            entry(4, "splunk", "soc", "measure"),
            entry(3, "splunk", "soc", "retired"),
            entry(2, "sentinel", "prod", "measure"),
            entry(2, "sentinel", "both", "measure"),
        ]
    );
    let change: Vec<&str> = list(&report, "entries")
        .iter()
        .map(|row| text(row, "change"))
        .collect();
    assert_eq!(change, vec!["added", "deleted", "modified", "modified"]);
    assert_eq!(report.outcome.data["selection"], Json::str("changed"));
}

/// #5396: another workspace of the repository changes its own rules and
/// settings, not this one's, also when the files have the same names.
#[test]
fn changed_reads_no_file_of_another_workspace() {
    let ws = workspace(&[("login", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let other = "other/objects/rules/login.yaml";
    let text = rule(2, &splunk_block("PRODUCTION"));
    write(ws.path(), other, &text);
    pushed(ws.path(), |ws| {
        write(ws, other, &text.replace("Rule 2.", "Rule 2, reworded."));
        write(ws, "other/objects/rules/team/sub.yaml", &text);
        write(
            ws,
            "other/.opentide/configurations/backtest.toml",
            "not a setting",
        );
    });
    let report = plan(ws.path(), &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(entries(&report), vec![]);
    assert_eq!(list(&report, "selection_warnings"), []);
}

/// `--changed` names the changed rule files that sit in subfolders of the
/// rules folder, which it does not measure: only those, never a file outside
/// the folder or a rule file directly in it.
#[test]
fn changed_names_the_rule_files_in_subfolders_it_does_not_measure() {
    let ws = workspace(&[("kept", rule(1, &sentinel_block("PRODUCTION", "")))]);
    write(
        ws.path(),
        "objects/rules/nested/b.yaml",
        &rule(2, &sentinel_block("PRODUCTION", "")),
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/nested/b.yaml",
            &rule(2, &sentinel_block("PRODUCTION", "")).replace("Rule 2.", "Rule 2, reworded."),
        );
        write(
            ws,
            "objects/rules/nested/deeper/c.yml",
            &rule(3, &sentinel_block("PRODUCTION", "")),
        );
        write(
            ws,
            "objects/rules/kept.yaml",
            &rule(1, &sentinel_block("PRODUCTION", "")).replace("Rule 1.", "Rule 1, reworded."),
        );
        write(ws, "README.md", "not a rule\n");
        write(ws, "docs/notes.yaml", "not: a rule\n");
        write(ws, "objects/rules/nested/notes.txt", "not a rule\n");
    });
    let report = plan(ws.path(), &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        list(&report, "selection_warnings"),
        [Json::str(
            "2 changed rule file(s) in subfolders of objects/rules are not measured: \
             objects/rules/nested/b.yaml, objects/rules/nested/deeper/c.yml"
        )]
    );
    assert_eq!(
        entries(&report),
        vec![
            entry(1, "sentinel", "prod", "measure"),
            entry(1, "sentinel", "both", "measure"),
        ]
    );
}

#[test]
fn changed_with_nothing_changed_is_skipped() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    pushed(ws.path(), |ws| write(ws, "README.md", "not a rule\n"));
    let report = plan(ws.path(), &changed());
    assert_eq!(report.outcome.status, Status::Skipped);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(entries(&report), vec![]);
}

#[test]
fn changed_outside_a_checkout_is_a_usage_error() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let report = plan(ws.path(), &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(failure_code(&report), "usage_error");
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().argument.as_deref(),
        Some("--changed")
    );
    assert!(
        report
            .outcome
            .failure
            .as_ref()
            .unwrap()
            .message
            .starts_with("--changed needs a git checkout")
    );
}

// ---- the window ----------------------------------------------------------

fn window(report: &opentide_cli::commands::Report) -> (String, String, i64) {
    let window = &report.outcome.data["window"];
    (
        text(window, "from").to_owned(),
        text(window, "to").to_owned(),
        window.get("days").and_then(Json::as_i64).unwrap(),
    )
}

/// The window is `[backtest] window` whole days, ending at the last UTC
/// midnight at least an hour before now.
#[test]
fn the_window_ends_at_the_last_midnight_an_hour_before_now() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    assert_eq!(
        window(&plan(ws.path(), &all())),
        (
            "2026-11-20T00:00:00Z".into(),
            "2026-12-04T00:00:00Z".into(),
            14
        )
    );
    let args = Args {
        window: Some("7d".into()),
        plan: true,
        ..all()
    };
    // 00:59:59 is not an hour past midnight: the window ends the day before.
    assert_eq!(
        window(&run_at(ws.path(), &args, "2026-12-04T00:59:59Z")),
        (
            "2026-11-26T00:00:00Z".into(),
            "2026-12-03T00:00:00Z".into(),
            7
        )
    );
    assert_eq!(
        window(&run_at(ws.path(), &args, "2026-12-04T01:00:00Z")),
        (
            "2026-11-27T00:00:00Z".into(),
            "2026-12-04T00:00:00Z".into(),
            7
        )
    );
}

#[test]
fn the_window_follows_the_configuration_and_the_command_line_wins() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    write(
        ws.path(),
        ".opentide/configurations/backtest.toml",
        "[backtest]\nwindow = \"30d\"\n",
    );
    assert_eq!(window(&plan(ws.path(), &all())).2, 30);
    let args = Args {
        window: Some("3d".into()),
        ..all()
    };
    assert_eq!(window(&plan(ws.path(), &args)).2, 3);
}

#[test]
fn from_and_to_set_the_window() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let args = Args {
        from: Some("2026-11-01".into()),
        to: Some("2026-11-11".into()),
        ..all()
    };
    assert_eq!(
        window(&plan(ws.path(), &args)),
        (
            "2026-11-01T00:00:00Z".into(),
            "2026-11-11T00:00:00Z".into(),
            10
        )
    );
}

// ---- usage errors and exit codes -----------------------------------------

fn usage(args: &Args) -> (String, String, Option<String>) {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let report = run_at(ws.path(), args, NOW);
    assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{args:?}");
    let failure = report.outcome.failure.as_ref().unwrap();
    (
        failure.code.clone(),
        failure.message.clone(),
        failure.argument.clone(),
    )
}

fn base() -> Args {
    Args {
        plan: true,
        ..all()
    }
}

#[test]
fn changed_cannot_be_combined_with_file_or_uuid() {
    let message = "--changed cannot be combined with --file or --uuid";
    for args in [
        Args {
            files: vec!["a.yaml".into()],
            ..changed()
        },
        Args {
            uuids: vec![uuid(1)],
            ..changed()
        },
    ] {
        assert_eq!(
            usage(&Args { plan: true, ..args }),
            (
                "usage_error".into(),
                message.into(),
                Some("--changed".into())
            )
        );
    }
}

#[test]
fn all_cannot_be_combined_with_another_selector() {
    let message = "--all cannot be combined with --changed, --file or --uuid";
    for args in [
        Args {
            changed: true,
            ..base()
        },
        Args {
            files: vec!["a.yaml".into()],
            ..base()
        },
        Args {
            uuids: vec![uuid(1)],
            ..base()
        },
    ] {
        assert_eq!(
            usage(&args),
            ("usage_error".into(), message.into(), Some("--all".into()))
        );
    }
}

#[test]
fn a_run_must_name_what_to_measure() {
    assert_eq!(
        usage(&Args {
            plan: true,
            ..Args::default()
        }),
        (
            "usage_missing_option".into(),
            "Name what to measure: --changed, --all, --file or --uuid".into(),
            Some("--changed".into())
        )
    );
}

#[test]
fn a_format_must_be_one_of_the_four() {
    let (code, message, argument) = usage(&Args {
        format: Some("tabel".into()),
        ..base()
    });
    assert_eq!(code, "usage_invalid_choice");
    assert_eq!(
        message,
        "--format must be one of table, json, markdown, sarif, not tabel"
    );
    assert_eq!(argument.as_deref(), Some("--format"));
}

#[test]
fn a_plan_is_a_table_or_json() {
    for format in ["markdown", "sarif"] {
        let (code, message, _) = usage(&Args {
            format: Some(format.into()),
            ..base()
        });
        assert_eq!(code, "usage_invalid_choice");
        assert_eq!(
            message,
            format!("--plan prints a table or json, not {format}")
        );
    }
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    for format in ["table", "json"] {
        let args = Args {
            format: Some(format.into()),
            ..base()
        };
        assert_eq!(
            run_at(ws.path(), &args, NOW).outcome.exit_code,
            ExitCode::Success,
            "{format}"
        );
    }
}

#[test]
fn a_window_is_whole_days_from_one_to_ninety() {
    for bad in ["0d", "91d", "14", "14h", "1.5d", "-1d", "d"] {
        let (code, message, argument) = usage(&Args {
            window: Some(bad.into()),
            ..base()
        });
        assert_eq!(code, "usage_invalid_value", "{bad}");
        assert_eq!(
            message,
            format!("--window must be whole days from 1d to 90d, like 14d, not {bad}")
        );
        assert_eq!(argument.as_deref(), Some("--window"));
    }
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    for good in ["1d", "90d"] {
        let args = Args {
            window: Some(good.into()),
            ..base()
        };
        assert_eq!(
            run_at(ws.path(), &args, NOW).outcome.exit_code,
            ExitCode::Success,
            "{good}"
        );
    }
}

#[test]
fn from_and_to_come_together_and_apart_from_window() {
    let from = |value: &str| Args {
        from: Some(value.into()),
        ..base()
    };
    assert_eq!(
        usage(&from("2026-11-01")),
        (
            "usage_missing_option".into(),
            "--from needs --to".into(),
            Some("--from".into())
        )
    );
    assert_eq!(
        usage(&Args {
            to: Some("2026-11-01".into()),
            ..base()
        }),
        (
            "usage_missing_option".into(),
            "--to needs --from".into(),
            Some("--to".into())
        )
    );
    let (code, message, _) = usage(&Args {
        window: Some("7d".into()),
        to: Some("2026-11-11".into()),
        ..from("2026-11-01")
    });
    assert_eq!(code, "usage_error");
    assert_eq!(message, "--window cannot be combined with --from or --to");
    let (_, message, _) = usage(&Args {
        to: Some("11/11/2026".into()),
        ..from("2026-11-01")
    });
    assert_eq!(message, "--to must be a date as YYYY-MM-DD, not 11/11/2026");
}

/// A window of `--from` and `--to` is at least a day and at most ninety.
#[test]
fn from_and_to_bound_the_window() {
    let span = |from: &str, to: &str| Args {
        from: Some(from.into()),
        to: Some(to.into()),
        ..base()
    };
    let (code, message, _) = usage(&span("2026-11-11", "2026-11-11"));
    assert_eq!(code, "usage_invalid_value");
    assert!(message.contains("window"), "{message}");
    let (_, message, _) = usage(&span("2026-11-12", "2026-11-11"));
    assert!(message.contains("window"), "{message}");
    let (_, message, _) = usage(&span("2026-01-01", "2026-04-02"));
    assert_eq!(message, "the window spans 91 days; the longest is 90");
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    assert_eq!(
        run_at(ws.path(), &span("2026-01-01", "2026-04-01"), NOW)
            .outcome
            .exit_code,
        ExitCode::Success
    );
}

#[test]
fn phases_and_samples_are_counts_of_at_least_one() {
    for (name, args) in [
        (
            "--phases",
            Args {
                phases: Some("0".into()),
                ..base()
            },
        ),
        (
            "--phases",
            Args {
                phases: Some("two".into()),
                ..base()
            },
        ),
        (
            "--samples",
            Args {
                samples: Some("0".into()),
                ..base()
            },
        ),
        (
            "--samples",
            Args {
                samples: Some("-1".into()),
                ..base()
            },
        ),
    ] {
        let (code, _, argument) = usage(&args);
        assert_eq!(code, "usage_invalid_value");
        assert_eq!(argument.as_deref(), Some(name));
    }
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let args = Args {
        phases: Some("1".into()),
        samples: Some("1".into()),
        ..base()
    };
    assert_eq!(
        run_at(ws.path(), &args, NOW).outcome.exit_code,
        ExitCode::Success
    );
}

/// `--calibrate` takes the catalogue by itself, and refuses what it does not
/// mean: a change, a plan, a base, entity samples, a SARIF report.
#[test]
fn calibrate_is_a_report_over_the_catalogue() {
    let alone = Args {
        calibrate: true,
        ..Args::default()
    };
    assert_eq!(alone.check().unwrap().scope, Scope::All);
    let named = Args {
        calibrate: true,
        uuids: vec![uuid(1)],
        ..Args::default()
    };
    assert_eq!(named.check().unwrap().scope, Scope::Named);
    for (args, option) in [
        (
            Args {
                changed: true,
                ..alone.clone()
            },
            "--calibrate",
        ),
        (
            Args {
                plan: true,
                ..alone.clone()
            },
            "--calibrate",
        ),
        (
            Args {
                no_base: true,
                ..alone.clone()
            },
            "--calibrate",
        ),
        (
            Args {
                samples: Some("3".into()),
                ..alone.clone()
            },
            "--calibrate",
        ),
        (
            Args {
                format: Some("sarif".into()),
                ..alone.clone()
            },
            "--format",
        ),
    ] {
        let found = usage(&args);
        let code = if option == "--format" {
            "usage_invalid_choice"
        } else {
            "usage_error"
        };
        assert_eq!(found.0, code, "{args:?}");
        assert_eq!(found.2, Some(option.into()), "{args:?}");
    }
}

/// A `backtest.toml` that fails validation stops the run with exit 2, never a
/// pass, naming the file and the key.
#[test]
fn an_invalid_backtest_toml_is_exit_two() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    write(
        ws.path(),
        ".opentide/configurations/backtest.toml",
        "[budget]\nalerts_per_day = 5\n",
    );
    let report = plan(ws.path(), &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(failure_code(&report), "backtest_unknown_key");
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        ".opentide/configurations/backtest.toml (budget.alerts_per_day): [budget]: unknown key \
         \"alerts_per_day\"."
    );
    assert_eq!(list(&report, "diagnostics").len(), 1);
}

/// A `deployment.toml` that does not read stops every run with exit 2 before
/// a rule is routed, rather than leave each block unrouted and pass (#5408).
#[test]
fn an_invalid_deployment_toml_is_exit_two() {
    const BROKEN: &str = "[[statuses]]\nname = 5\n";
    const FILE: &str = ".opentide/configurations/deployment.toml";
    let rules = [("a", rule(1, &sentinel_block("PRODUCTION", "")))];
    let refused = |report: &opentide_cli::commands::Report, from: &str| {
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        assert_eq!(failure_code(report), "schema_validation");
        let message = &report.outcome.failure.as_ref().unwrap().message;
        assert!(
            message.starts_with(from) && message.contains("statuses.0.name: expected a string"),
            "{message}"
        );
    };
    let ws = workspace(&rules);
    write(ws.path(), FILE, BROKEN);
    let calibrate = Args {
        calibrate: true,
        ..all()
    };
    for args in [all(), calibrate] {
        refused(
            &run_at(ws.path(), &args, NOW),
            "deployment.toml is invalid: ",
        );
    }
    refused(&plan(ws.path(), &all()), "deployment.toml is invalid: ");
    // `--changed` reads the base commit's file, which a change cannot correct.
    let ws = workspace(&rules);
    write(ws.path(), FILE, BROKEN);
    pushed(ws.path(), |ws| {
        write(ws, FILE, UNIVERSAL);
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("STAGING", "")),
        );
    });
    refused(
        &plan(ws.path(), &changed()),
        "the base commit's configuration",
    );
}

/// A warning-level finding (an expired exception) does not stop the run.
#[test]
fn a_warning_does_not_stop_the_run() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    write(
        ws.path(),
        ".opentide/configurations/backtest.toml",
        &format!(
            "[[exceptions]]\nname = \"OLD\"\nrule = \"{}\"\ndaily_mean = 20\ndaily_peak = 40\nreason = \"x\"\nowner = \"y\"\nexpires = 2020-01-01\n",
            uuid(1)
        ),
    );
    assert_eq!(plan(ws.path(), &all()).outcome.exit_code, ExitCode::Success);
}

/// A run that measures, with no credential set, reports each tenant
/// `unreachable` and passes: unset credentials are never exit 2.
#[test]
fn a_run_without_credentials_reports_unreachable_and_passes() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let report = run_at(ws.path(), &all(), NOW);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(report.outcome.failure, None);
    let statuses: Vec<&str> = list(&report, "results")
        .iter()
        .map(|result| text(result, "status"))
        .collect();
    assert_eq!(statuses, vec!["unreachable", "unreachable"]);
}

// ---- --tenant, backtest.toml that cannot be read, hidden ------------------

/// A `--tenant` no platform in scope configures is a usage error, not an empty
/// plan that passes: a typo in CI would measure nothing. A tenant that exists
/// but is not reached by a released rule is not one.
#[test]
fn a_tenant_no_platform_in_scope_configures_is_a_usage_error() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let tenant = |names: &[&str], platform: Option<&str>| Args {
        tenants: names.iter().map(|name| (*name).to_owned()).collect(),
        platforms: platform.map(|p| vec![p.to_owned()]).unwrap_or_default(),
        ..all()
    };
    let report = plan(ws.path(), &tenant(&["typo"], None));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.code, "usage_invalid_value");
    assert_eq!(failure.argument.as_deref(), Some("--tenant"));
    assert_eq!(
        failure.message,
        "no tenant named \"typo\" on the platforms in scope; configured: prod, lab, both, \
         reserved, soc"
    );
    // The second name is the unknown one.
    let report = plan(ws.path(), &tenant(&["prod", "typo"], None));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    // `lab` is Sentinel's, so with `--platform splunk` it names nothing.
    let report = plan(ws.path(), &tenant(&["lab"], Some("splunk")));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        "no tenant named \"lab\" on the platforms in scope; configured: soc"
    );
    // A configured tenant a released rule does not reach is an empty plan.
    let report = plan(ws.path(), &tenant(&["lab"], None));
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(entries(&report), vec![]);
}

/// A `backtest.toml` that cannot be read is exit 2 naming the file, never the
/// bundled defaults in its place.
#[test]
fn a_backtest_toml_that_cannot_be_read_is_exit_two() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let file = ws.path().join(".opentide/configurations/backtest.toml");
    std::fs::write(&file, b"[budget]\ndaily_mean = 1\n# \xff\xfe\n").unwrap();
    let report = plan(ws.path(), &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(failure_code(&report), "backtest_invalid_value");
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        ".opentide/configurations/backtest.toml cannot be read: it is not valid UTF-8"
    );
    std::fs::remove_file(&file).unwrap();
    std::fs::create_dir(&file).unwrap();
    let report = plan(ws.path(), &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        ".opentide/configurations/backtest.toml cannot be read: it is a directory"
    );
    // And the file itself, valid, is read.
    std::fs::remove_dir(&file).unwrap();
    std::fs::write(&file, "[budget]\ndaily_mean = 1\n").unwrap();
    assert_eq!(plan(ws.path(), &all()).outcome.exit_code, ExitCode::Success);
}

#[test]
fn a_tenant_named_where_no_platform_in_scope_has_one_says_none_is_configured() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let report = plan(
        ws.path(),
        &Args {
            tenants: vec!["prod".into()],
            platforms: vec!["elastic".into()],
            ..all()
        },
    );
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        "no tenant named \"prod\" on the platforms in scope; configured: none"
    );
}

/// A block whose status deployed to no tenant retires nothing when it is dropped.
#[test]
fn dropping_a_block_that_no_status_deployed_retires_nothing() {
    for status in ["DESIGN", "SOMEDAY"] {
        let both = format!(
            "{}{}",
            sentinel_block("PRODUCTION", ""),
            splunk_block(status)
        );
        let ws = workspace(&[("a", rule(1, &both))]);
        pushed(ws.path(), |ws| {
            write(
                ws,
                "objects/rules/a.yaml",
                &rule(1, &sentinel_block("PRODUCTION", "")),
            );
        });
        let report = plan(ws.path(), &changed());
        assert!(
            entries(&report)
                .iter()
                .all(|(_, platform, _, _)| platform == "sentinel"),
            "{status}: {:?}",
            entries(&report)
        );
        assert!(!entries(&report).is_empty(), "{status}");
    }
}

#[test]
fn a_changed_file_that_is_no_rule_is_warned_about_and_not_measured() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    pushed(ws.path(), |ws| {
        write(ws, "objects/rules/b.yaml", "name: [\n");
    });
    let report = plan(ws.path(), &changed());
    assert_eq!(
        list(&report, "selection_warnings"),
        [Json::str(
            "objects/rules/b.yaml is not a rule document that opentide can read, so it is not \
             measured"
        )]
    );
    assert_eq!(entries(&report), vec![]);
}

/// A commit whose file is gone from the object store is a failed command.
#[test]
fn a_change_that_git_cannot_read_fails_the_command() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("STAGING", "")),
        );
    });
    let blob = isolate::git_output(
        ws.path(),
        &["rev-parse", "HEAD~1:objects/rules/a.yaml"],
        None,
    );
    let blob = String::from_utf8(blob.stdout).unwrap();
    let (folder, file) = blob.trim().split_at(2);
    std::fs::remove_file(ws.path().join(".git/objects").join(folder).join(file)).unwrap();
    let report = plan(ws.path(), &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(failure_code(&report), "command_failed");
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.argument.as_deref(), Some("--changed"));
    assert!(failure.message.contains(blob.trim()), "{}", failure.message);
}

#[cfg(unix)]
#[test]
fn a_backtest_toml_that_is_a_link_to_itself_is_exit_two() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let file = ws.path().join(".opentide/configurations/backtest.toml");
    std::os::unix::fs::symlink("backtest.toml", &file).unwrap();
    let report = plan(ws.path(), &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(
        message.starts_with(".opentide/configurations/backtest.toml cannot be read: "),
        "{message}"
    );
}

/// `relative` below `folder`, with the system's separators, as a whole path is shown.
fn in_full(folder: &Path, relative: &str) -> PathBuf {
    folder.join(relative).components().collect()
}

/// The parent instance's `backtest.toml`, outside the repository, is named by
/// its whole path.
#[test]
fn a_parent_backtest_toml_that_is_wrong_is_named_by_its_whole_path() {
    let parent = tempfile::tempdir().unwrap();
    let parent = dunce::canonicalize(parent.path())
        .map(|path| (parent, path))
        .unwrap();
    let ws = parent.1.join("ws");
    write(
        &ws,
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    write(
        &ws,
        "objects/rules/a.yaml",
        &rule(1, &sentinel_block("PRODUCTION", "")),
    );
    let file = in_full(&parent.1, ".opentide/configurations/backtest.toml");
    write(
        &parent.1,
        ".opentide/configurations/backtest.toml",
        "[budget\n",
    );
    let report = plan(&ws, &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(
        message.starts_with(&format!("{}: ", file.display())),
        "{message}"
    );
    std::fs::remove_file(&file).unwrap();
    std::fs::create_dir(&file).unwrap();
    let report = plan(&ws, &all());
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        format!("{} cannot be read: it is a directory", file.display())
    );
}

#[test]
fn a_rule_of_a_folder_outside_the_repository_is_named_by_its_whole_path() {
    let parent = tempfile::tempdir().unwrap();
    let parent_path = dunce::canonicalize(parent.path()).unwrap();
    let ws = parent_path.join("ws");
    write(
        &ws,
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    write(
        &ws,
        ".opentide/configurations/paths.toml",
        "[paths.objects]\nrule = \"../shared\"\n",
    );
    write(
        &parent_path,
        "shared/a.yaml",
        &rule(1, &sentinel_block("PRODUCTION", "")),
    );
    let report = plan(&ws, &all());
    let listed: Vec<&str> = list(&report, "entries")
        .iter()
        .map(|entry| text(entry.get("rule").unwrap(), "path"))
        .collect();
    let file = in_full(&parent_path, "shared/a.yaml").display().to_string();
    assert!(!listed.is_empty(), "{:?}", report.outcome);
    assert!(listed.iter().all(|path| *path == file), "{listed:?}");
}

/// The selection warnings are in the document too, so `--format json`, which
/// prints it alone, keeps them.
#[test]
fn the_selection_warnings_are_in_the_document() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    write(
        ws.path(),
        "objects/rules/nested/b.yaml",
        &rule(2, &sentinel_block("PRODUCTION", "")),
    );
    let report = plan(ws.path(), &all());
    assert_eq!(
        list(&report, "selection_warnings"),
        [Json::str(
            "1 rule file(s) in subfolders of objects/rules are not measured: a rule file sits \
             directly in the rules folder"
        )]
    );
}

/// `opentide <args>`'s stdout and exit code, through the whole command line.
fn cli(ws: &Path, args: &[&str]) -> (i32, String) {
    let ran = Cli::at(ws).run(args);
    (ran.code, output_schema::checked_stdout(ran.stdout))
}

/// `--plan --format json` prints the plan document whole, and `--output`
/// writes the text it would print (or the document, with `--format json`).
#[test]
fn the_plan_is_printed_or_written_as_text_or_json() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", "")))]);
    let (code, out) = cli(
        ws.path(),
        &["backtest", "--all", "--plan", "--format", "json"],
    );
    assert_eq!(code, 0, "{out}");
    let document = Json::parse(&out).expect("--format json prints the document alone");
    assert!(document.get("summary").is_some(), "{out}");
    assert!(document.get("entries").is_some(), "{out}");
    let (code, _) = cli(
        ws.path(),
        &["backtest", "--all", "--plan", "--output", "plan.txt"],
    );
    assert_eq!(code, 0);
    let written = std::fs::read_to_string(ws.path().join("plan.txt")).unwrap();
    assert!(written.contains("Rule 1 ("), "{written}");
    assert!(
        written.ends_with('\n') && !written.ends_with("\n\n"),
        "{written:?}"
    );
    let (code, _) = cli(
        ws.path(),
        &[
            "backtest",
            "--all",
            "--plan",
            "--format",
            "json",
            "--output",
            "plan.json",
        ],
    );
    assert_eq!(code, 0);
    let written = std::fs::read_to_string(ws.path().join("plan.json")).unwrap();
    assert!(Json::parse(&written).is_ok(), "{written}");
}

/// The command is listed in `--help` and in `commands`, and eleven platforms'
/// `backtest` capability is available.
#[test]
fn the_command_is_listed_and_eleven_capabilities_are_available() {
    let ws = workspace(&[]);
    for args in [&["--help"][..], &["commands"]] {
        let (code, out) = cli(ws.path(), args);
        assert_eq!(code, 0, "{args:?}");
        assert!(out.contains("backtest"), "{args:?}: {out}");
    }
    let (code, out) = cli(ws.path(), &["--json", "commands"]);
    assert_eq!(code, 0);
    let document = Json::parse(&out).unwrap();
    let listed: Vec<&str> = document
        .get("commands")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|command| text(command, "path"))
        .collect();
    assert!(listed.contains(&"backtest"), "{listed:?}");
    let (code, out) = cli(ws.path(), &["backtest", "--help"]);
    assert_eq!(code, 0);
    assert!(out.contains("--plan"), "{out}");
    let available = opentide_schema::platforms::PLATFORMS
        .iter()
        .filter(|row| row.backtest.is_available())
        .count();
    assert_eq!(available, 11);
}

// ---- a tenant's own setup -------------------------------------------------

/// Each tenant is routed with its own `[tenants.setup]`: an Exabeam rule is
/// not counted on the tenant whose setup has `test_mode = true`, and counted
/// on the one whose setup has not, never the other way round.
#[test]
fn each_tenant_is_routed_with_its_own_setup() {
    let ws = workspace(&[]);
    write(
        ws.path(),
        ".opentide/configurations/platforms/exabeam.toml",
        r#"[platform]
enabled = true
name = "Exabeam"

[[tenants]]
name = "live"
strategies = ["RELEASE"]
[tenants.setup]
region = "eu"
client_id = "$EXABEAM_CLIENT_ID"
client_secret = "$EXABEAM_CLIENT_SECRET"

[[tenants]]
name = "trial"
strategies = ["RELEASE"]
[tenants.setup]
region = "eu"
test_mode = true
client_id = "$EXABEAM_CLIENT_ID"
client_secret = "$EXABEAM_CLIENT_SECRET"
"#,
    );
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &rule(
            1,
            "  exabeam:\n    schema: platform::exabeam::1.0\n    status: PRODUCTION\n    sequences:\n      - query: 'a'\n",
        ),
    );
    let report = plan(ws.path(), &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        entries(&report),
        vec![
            entry(1, "exabeam", "live", "measure"),
            entry(1, "exabeam", "trial", "measure"),
        ]
    );
    let rows = list(&report, "entries");
    assert_eq!(rows[0].get("not_counted"), Some(&Json::Null));
    assert_eq!(
        text(&rows[1], "not_counted"),
        "test_mode is on: the rule triggers with no outcome, so its triggers are reported beside the budget"
    );
}
