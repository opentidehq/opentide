//! One finding has one level wherever it is shown (`specs/linting.md`, #5134):
//! `opentide lint`, `opentide validate`, the language server and the MCP server
//! read the same `lint.toml` through the same resolver. And what the command
//! line prints of it: `--plan`, an advisory, what a run could not judge, and
//! the tenants a condition names.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a command that does not answer as expected is a failure"
)]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;

use std::path::Path;

use cli::Cli;
use opentide_analysis::{AnalyzeRequest, MemoryWorkspace};
use opentide_cli::env::Env;
use opentide_cli::mcp::{Answer, Server};
use opentide_core::LanguageId;
use opentide_lsp::server::{ObjectFindings, query_findings};
use serde_json::{Value, json};

const RULE: &str = "objects/rules/encoded-powershell.yaml";
const OBJECTIVE: &str = "objects/objectives/scripts.yaml";
const LINT: &str = ".opentide/configurations/lint.toml";
const CODE: &str = "kql_unscoped_search";
const QUERY: &str = "search \"powershell\"\n| where TimeGenerated > ago(1h)\n";

fn write(ws: &Path, path: &str, text: &str) {
    let file = ws.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// A workspace of one Sentinel rule whose query has one lint, with its
/// objective, two tenants and `lint` as its `lint.toml`.
fn workspace(lint: &str) -> tempfile::TempDir {
    let scratch = tempfile::tempdir().unwrap();
    let ws = scratch.path();
    write(ws, LINT, lint);
    write(
        ws,
        ".opentide/configurations/platforms/sentinel.toml",
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"live\"\nstrategies = [\"RELEASE\"]\n\n\
         [[tenants]]\nname = \"lab\"\nstrategies = [\"PREVIEW\"]\n",
    );
    write(
        ws,
        OBJECTIVE,
        "name: Scripts\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: a@b.c\n\
         objective:\n  priority: High\n",
    );
    write(ws, RULE, &rule());
    scratch
}

fn rule() -> String {
    let query = QUERY.replace('\n', "\n      ");
    format!(
        "name: Encoded PowerShell\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: a@b.c\n\
         detection_model: 00000000-0000-4000-8002-000000000001\nresponse:\n  alert_severity: High\n\
         configurations:\n  sentinel:\n    status: PRODUCTION\n    query: |\n      {}\n",
        query.trim_end()
    )
}

fn lint(ws: &Path, args: &[&str]) -> (i32, Value) {
    let line: Vec<&str> = ["--json", "lint"].iter().chain(args).copied().collect();
    let ran = Cli::at(ws).run(&line);
    (ran.code, ran.json())
}

/// The entry of `CODE` in `lint --json`.
fn entry(ws: &Path) -> Option<Value> {
    let (_, report) = lint(ws, &[]);
    let findings = report["findings"].as_array().unwrap().clone();
    findings.into_iter().find(|finding| finding["code"] == CODE)
}

/// The engine's findings on a text.
fn analyzed(text: &str, language: LanguageId) -> Vec<opentide_core::Diagnostic> {
    let request = AnalyzeRequest {
        uri: "file:///it".to_owned(),
        language,
        text: text.to_owned(),
    };
    opentide_analysis::analyze(&MemoryWorkspace::default(), request).diagnostics
}

/// The severity the editor shows `code` of the rule at.
fn in_editor(ws: &Path, code: &str) -> Option<opentide_core::Severity> {
    let text = std::fs::read_to_string(ws.join(RULE)).unwrap();
    let analysis = analyzed(&text, LanguageId::TideYaml);
    ObjectFindings::validate(ws)
        .for_file(&ws.join(RULE), &text, &analysis)
        .into_iter()
        .find(|found| found.code == code)
        .map(|found| found.severity)
}

/// The severity the editor shows `CODE` of a query file of the workspace at.
fn in_query_file(ws: &Path) -> Option<opentide_core::Severity> {
    let analysis = analyzed(QUERY, LanguageId::Kql);
    query_findings(Some(ws), &analysis)
        .into_iter()
        .find(|found| found.code == CODE)
        .map(|found| found.severity)
}

/// What the MCP server's `validate_query` answers for the query.
fn in_mcp(ws: &Path, query: &str) -> Value {
    in_mcp_on(ws, query, "sentinel")
}

fn in_mcp_on(ws: &Path, query: &str, platform: &str) -> Value {
    let shown = ws.to_string_lossy().into_owned();
    let env = Env::from_pairs([
        ("OPENTIDE_REPO_ROOT", shown.clone()),
        ("OPENTIDE_TIDE_WORKSPACE", shown),
    ]);
    let server = Server::new(env, Some(ws.to_path_buf()), None, "1.0.0", None);
    let arguments = json!({"query": query, "platform": platform});
    let Answer::Result(result) = server.call("validate_query", arguments.as_object().unwrap())
    else {
        panic!("validate_query: not a result");
    };
    serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap()
}

fn mcp_severity(answer: &Value) -> Option<String> {
    let diagnostics = answer["diagnostics"].as_array().unwrap();
    let found = diagnostics.iter().find(|found| found["code"] == CODE)?;
    Some(found["severity"].as_str().unwrap().to_owned())
}

#[test]
fn one_finding_has_one_level_in_all_four_places() {
    use opentide_core::Severity::{Error, Hint, Information, Warning};
    for (level, severity, mcp) in [
        ("error", Error, "error"),
        ("warning", Warning, "warning"),
        ("advisory", Information, "advisory"),
        ("info", Hint, "note"),
    ] {
        let scratch = workspace(&format!("[codes]\n{CODE} = \"{level}\"\n"));
        let ws = scratch.path();
        let found = entry(ws).unwrap();
        assert_eq!(found["severity"], level);
        assert_eq!(found["level_from"], format!("[codes] {CODE}"));
        assert_eq!(in_editor(ws, CODE), Some(severity), "{level}");
        assert_eq!(in_query_file(ws), Some(severity), "{level}");
        let answer = in_mcp(ws, QUERY);
        assert_eq!(mcp_severity(&answer).as_deref(), Some(mcp));
        // A lint says nothing of whether the platform takes the query.
        assert_eq!(answer["valid"], true, "{level}: {answer}");
        // Nor does `validate`, which reports no lint at another level.
        let validated = Cli::at(ws).run(&["--json", "validate"]);
        assert!(!validated.stdout.contains(CODE), "{}", validated.stdout);
    }
}

#[test]
fn a_lint_that_is_off_is_shown_nowhere() {
    let scratch = workspace(&format!("[codes]\n{CODE} = \"off\"\n"));
    let ws = scratch.path();
    assert_eq!(entry(ws), None);
    assert_eq!(in_editor(ws, CODE), None);
    assert_eq!(in_query_file(ws), None);
    assert_eq!(mcp_severity(&in_mcp(ws, QUERY)), None);
}

const VISIBILITY: &str = ".opentide/configurations/visibility.toml";
const UNKNOWN: &str = "kql_unknown_table";
const COPY: &str = "objects/rules/encoded-powershell-copy.yaml";

fn log_source(system: &str, name: &str) -> String {
    format!("[[logsources]]\nname = \"{name}\"\ndescription = \"x\"\nsystem = \"{system}\"\n\n")
}

/// Two Sentinel rules that read the table `name`, the second in development.
fn readers(lint: &str, name: &str) -> tempfile::TempDir {
    let scratch = workspace(lint);
    let ws = scratch.path();
    let rule = rule().replace("search \"powershell\"", name);
    write(ws, RULE, &rule);
    let copy = rule
        .replace("8003-000000000001", "8003-000000000002")
        .replace("Encoded PowerShell", "Encoded PowerShell copy")
        .replace("PRODUCTION", "DEVELOPMENT");
    write(ws, COPY, &copy);
    scratch
}

/// The findings of `code` in `lint --json`.
fn all_of(ws: &Path, code: &str, args: &[&str]) -> Vec<Value> {
    let (_, report) = lint(ws, args);
    let mut findings = report["findings"].as_array().unwrap().clone();
    findings.retain(|finding| finding["code"] == code);
    findings
}

fn paths(finding: &Value) -> Vec<&str> {
    let places = finding["places"].as_array().unwrap();
    places
        .iter()
        .map(|at| at["path"].as_str().unwrap())
        .collect()
}

#[test]
fn an_unknown_table_is_one_finding_and_a_warning_once_the_workspace_declares_its_tables() {
    use opentide_core::Severity::{Hint, Warning};
    let scratch = readers("", "Mystery_CL");
    let ws = scratch.path();
    let query = "Mystery_CL\n| where TimeGenerated > ago(1h)\n";
    let in_mcp = || in_mcp(ws, query)["diagnostics"][0]["severity"].clone();
    let one = |level: &str, from: &str| {
        let found = all_of(ws, UNKNOWN, &[]);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0]["severity"], level);
        assert_eq!(found[0]["level_from"], from);
        assert_eq!(paths(&found[0]), [COPY, RULE]);
        assert_eq!(found[0]["path"], COPY);
        assert_eq!(
            found[0]["help"],
            "declare it once: a [[logsources]] entry with name = \"Mystery_CL\" and system = \"sentinel\" in visibility.toml \
             (https://opentide.org/docs/cli/lint-rules/kql_unknown_table/)"
        );
        let plan = Cli::at(ws).run(&["lint", "--plan", RULE]).stdout;
        let rows: Vec<&str> = plan.lines().filter(|row| row.contains(UNKNOWN)).collect();
        assert_eq!(rows.len(), 1, "{plan}");
        let row: Vec<&str> = rows[0].split_whitespace().skip(1).collect();
        assert_eq!(row.join(" "), format!("{level} {from}"));
    };
    one("info", "default: the workspace has no visibility.toml");
    assert_eq!(in_editor(ws, UNKNOWN), Some(Hint));
    assert_eq!(in_mcp(), "note");
    assert_eq!(Cli::at(ws).run(&["lint", "--strict"]).code, 0);

    // A file for another platform is a visibility.toml.
    write(ws, VISIBILITY, &log_source("splunk", "other"));
    one("warning", "default");
    assert_eq!(in_editor(ws, UNKNOWN), Some(Warning));
    assert_eq!(in_mcp(), "warning");
    assert_eq!(Cli::at(ws).run(&["lint", "--strict"]).code, 1);

    // The one fix resolves it for both rules.
    write(ws, VISIBILITY, &log_source("sentinel", "Mystery_CL"));
    assert!(all_of(ws, UNKNOWN, &[]).is_empty());
}

#[test]
fn a_table_that_is_not_declared_is_one_finding_each_rule_judged_by_its_own_settings() {
    const CODE: &str = "kql_table_not_declared";
    let off = "[[overrides]]\nname = \"drafts\"\nconditions = { status = [\"DEVELOPMENT\"] }\n\
               codes = { kql_table_not_declared = \"LEVEL\" }\n";
    let declared = log_source("sentinel", "Mine_CL");
    let scratch = readers("", "SecurityEvent");
    let ws = scratch.path();
    assert!(all_of(ws, CODE, &[]).is_empty());
    write(ws, VISIBILITY, &declared);
    let found = all_of(ws, CODE, &[]);
    assert_eq!(found.len(), 1);
    assert_eq!(paths(&found[0]), [COPY, RULE]);
    write(ws, LINT, &off.replace("LEVEL", "error"));
    let narrowed = all_of(ws, CODE, &["--file", RULE]);
    assert_eq!(narrowed.len(), 1);
    assert_eq!(narrowed[0]["path"], RULE);
    assert_eq!(narrowed[0]["severity"], "error");
    assert_eq!(narrowed[0]["level_from"], "override drafts");
    write(ws, LINT, &off.replace("LEVEL", "off"));
    assert_eq!(paths(&all_of(ws, CODE, &[])[0]), [RULE]);
    assert!(all_of(ws, CODE, &["--file", COPY]).is_empty());
}

/// #5135: a comment allows the finding where it is written, and the other
/// places are reported with their own level.
#[test]
fn a_comment_leaves_out_its_own_place_of_a_finding_on_the_workspace() {
    let scratch = readers("[metadata]\nenabled = false\n", "Mystery_CL");
    let ws = scratch.path();
    let allow = |path: &str| {
        let text = std::fs::read_to_string(ws.join(path)).unwrap();
        let comment = format!("query: | # opentide:allow {UNKNOWN} -- arrives in May\n");
        let allowed = text.replace("query: |\n", &comment);
        assert_ne!(allowed, text);
        write(ws, path, &allowed);
    };
    let read = |args: &[&str]| {
        let (_, report) = lint(ws, args);
        let allowed: Vec<Value> = report["allowed"].as_array().unwrap().clone();
        let allowed = allowed
            .iter()
            .map(|at| at["path"].as_str().unwrap().to_owned());
        assert!(!report.to_string().contains("allow_unused"), "{report}");
        (all_of(ws, UNKNOWN, args), allowed.collect::<Vec<_>>())
    };
    allow(COPY);
    let (found, allowed) = read(&[]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["path"], RULE);
    assert_eq!(paths(&found[0]), [RULE]);
    assert_eq!(allowed, [COPY]);
    // Nor is it a place when only the other rule is linted, whose report has
    // no word of a comment in a file it is not about.
    let (found, allowed) = read(&["--file", RULE]);
    assert_eq!(paths(&found[0]), [RULE]);
    assert!(allowed.is_empty());
    assert!(read(&["--file", COPY]).0.is_empty());
    allow(RULE);
    assert_eq!(
        read(&[]),
        (Vec::new(), vec![COPY.to_owned(), RULE.to_owned()])
    );
}

/// A place in a file that `--fix` renames is at the file's new name, and so is
/// the comment that allows a finding in it.
#[test]
fn a_place_follows_the_file_that_fix_renames() {
    let scratch = readers("[metadata]\nenabled = false\n", "Mystery_CL");
    let ws = scratch.path();
    let old = "objects/rules/wrong.yaml";
    let misname = || std::fs::rename(ws.join(COPY), ws.join(old)).unwrap();
    misname();
    let found = all_of(ws, UNKNOWN, &["--fix"]);
    assert_eq!(paths(&found[0]), [COPY, RULE]);
    assert_eq!(found[0]["path"], COPY);
    misname();
    let annotated = Cli::at(ws).run(&["lint", "--fix", "--format", "sarif"]);
    let sarif: Value = serde_json::from_str(&annotated.stdout).unwrap();
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    let shared = results.iter().find(|found| found["ruleId"] == UNKNOWN);
    let at = &shared.unwrap()["locations"][0]["physicalLocation"];
    assert_eq!(at["artifactLocation"]["uri"], COPY);
    let text = std::fs::read_to_string(ws.join(COPY)).unwrap();
    let comment = format!("query: | # opentide:allow {UNKNOWN} -- arrives in May\n");
    write(ws, old, &text.replace("query: |\n", &comment));
    std::fs::remove_file(ws.join(COPY)).unwrap();
    assert_eq!(paths(&all_of(ws, UNKNOWN, &["--fix"])[0]), [RULE]);
}

#[test]
fn a_report_names_the_other_places_and_knows_the_finding_again() {
    let scratch = readers("", "Mystery_CL");
    let ws = scratch.path();
    let report = |format: &str| -> Value {
        let ran = Cli::at(ws).run(&["lint", "--check", "queries", "--format", format]);
        serde_json::from_str(&ran.stdout).unwrap()
    };
    let read = || {
        let sarif = report("sarif")["runs"][0]["results"][0].clone();
        let quality = report("codequality")[0].clone();
        let prints = [
            sarif["partialFingerprints"]["opentide/v1"].clone(),
            quality["fingerprint"].clone(),
        ];
        (sarif, prints)
    };
    let uri = |location: &Value| location["physicalLocation"]["artifactLocation"]["uri"].clone();
    let (before, prints) = read();
    assert_eq!(uri(&before["locations"][0]), COPY);
    let others = before["relatedLocations"].as_array().unwrap();
    assert_eq!(others.len(), 1);
    assert_eq!(uri(&others[0]), RULE);
    let rule = std::fs::read_to_string(ws.join(RULE)).unwrap();
    let read_at = rule.lines().position(|line| line.contains("Mystery_CL"));
    assert_eq!(
        others[0]["physicalLocation"]["region"]["startLine"],
        read_at.unwrap() + 1
    );
    // The finding is the same in whichever rule it is shown.
    std::fs::remove_file(ws.join(COPY)).unwrap();
    let (after, again) = read();
    assert_eq!(uri(&after["locations"][0]), RULE);
    assert!(after.get("relatedLocations").is_none());
    assert_eq!(again, prints);
}

#[test]
fn an_error_of_the_engine_is_no_lint_to_lower() {
    let broken = "SecurityEvent\n| wher EventID == 4688\n";
    let scratch = workspace("[queries]\nseverity = \"info\"\n");
    let ws = scratch.path();
    let answer = in_mcp(ws, broken);
    assert_eq!(answer["valid"], false, "{answer}");
    assert_eq!(answer["diagnostics"][0]["severity"], "error");
}

#[test]
fn an_override_reaches_the_editor_by_every_fact_of_the_rule() {
    for (conditions, applies) in [
        ("kinds = [\"rule\"], platforms = [\"sentinel\"]", true),
        ("paths = [\"objects/rules/encoded-*.yaml\"]", true),
        ("paths = [\"rules/*.yaml\"]", false),
        ("severity = [\"High\"], status = [\"PRODUCTION\"]", true),
        ("severity = [\"Low\"]", false),
        ("objective_priority = [\"High\"]", true),
        ("objective_priority = [\"Low\"]", false),
        // `live` takes released rules, `lab` the others.
        ("tenants = [\"live\"]", true),
        ("tenants = [\"lab\"]", false),
        ("uses = [\"join\"]", false),
    ] {
        let scratch = workspace(&format!(
            "[codes]\n{CODE} = \"info\"\n\n[[overrides]]\nname = \"it\"\nconditions = {{ {conditions} }}\n\
             codes = {{ {CODE} = \"advisory\" }}\n"
        ));
        let ws = scratch.path();
        let (level, editor) = if applies {
            ("advisory", opentide_core::Severity::Information)
        } else {
            ("info", opentide_core::Severity::Hint)
        };
        let found = entry(ws).unwrap();
        assert_eq!(found["severity"], level, "{conditions}");
        assert_eq!(in_editor(ws, CODE), Some(editor), "{conditions}");
        assert_eq!(
            found["level_from"] == "override it",
            applies,
            "{conditions}"
        );
    }
}

/// The rule of [`rule`] with `block` after its Sentinel one.
fn with_block(ws: &Path, block: &str) {
    write(ws, RULE, &format!("{}{block}", rule()));
}

const DEFENDER: &str =
    "  microsoft_defender:\n    status: PRODUCTION\n    query: |\n      search \"powershell\"\n";
const GRAYLOG: &str = "  graylog:\n    status: PRODUCTION\n    query: powershell\n";

#[test]
fn an_override_on_a_platform_reaches_that_block_alone() {
    let scratch = workspace(&format!(
        "[codes]\n{CODE} = \"info\"\n\n[[overrides]]\nname = \"it\"\n\
         conditions = {{ platforms = [\"sentinel\"] }}\ncodes = {{ {CODE} = \"advisory\" }}\n"
    ));
    let ws = scratch.path();
    with_block(ws, DEFENDER);
    let (_, report) = lint(ws, &[]);
    let levels: Vec<(&str, &str)> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|finding| finding["code"] == CODE)
        .map(|finding| {
            let platform = finding["field_path"][1].as_str().unwrap();
            (platform, finding["severity"].as_str().unwrap())
        })
        .collect();
    assert_eq!(
        levels,
        [("sentinel", "advisory"), ("microsoft_defender", "info")]
    );
}

#[test]
fn a_priority_reaches_the_objective_and_what_opentide_lsp_analyze_prints() {
    let scratch = workspace(&format!(
        "[[overrides]]\nname = \"it\"\nconditions = {{ objective_priority = [\"High\"] }}\n\
         codes = {{ metadata_recommended = \"advisory\", {CODE} = \"error\" }}\n"
    ));
    let ws = scratch.path();
    let (_, report) = lint(ws, &[]);
    let found = report["findings"].as_array().unwrap().iter();
    let on_objective = found
        .clone()
        .find(|found| found["code"] == "metadata_recommended" && found["path"] == OBJECTIVE)
        .unwrap();
    assert_eq!(on_objective["severity"], "advisory", "{report}");
    let text = std::fs::read_to_string(ws.join(RULE)).unwrap();
    let analysis = analyzed(&text, LanguageId::TideYaml);
    let shown = opentide_lsp::server::validate_file(ws, &ws.join(RULE), &text, &analysis);
    let shown = shown.iter().find(|found| found.code == CODE).unwrap();
    assert_eq!(shown.severity, opentide_core::Severity::Error);
}

#[test]
fn a_condition_on_a_tenant_or_status_that_is_not_there_is_an_error() {
    for (conditions, near) in [
        ("tenants = [\"lve\"]", "live"),
        ("status = [\"PRODUCTON\"]", "PRODUCTION"),
    ] {
        let scratch = workspace(&format!(
            "[[overrides]]\nname = \"it\"\nconditions = {{ {conditions} }}\ncodes = {{ {CODE} = \"off\" }}\n"
        ));
        let ws = scratch.path();
        let validated = Cli::at(ws).run(&["--json", "validate", "--check", "configuration"]);
        let report = validated.json().to_string();
        assert!(report.contains("lint_unknown_selector"), "{report}");
        assert!(report.contains(near), "{report}");
        let (code, report) = lint(ws, &[]);
        assert_eq!(code, 2, "{report}");
        assert_eq!(report["failure"]["code"], "lint_unknown_selector");
    }
}

#[test]
fn mcp_shows_a_note_of_the_engine_as_a_note_and_offers_the_live_check() {
    let scratch = workspace("");
    let ws = scratch.path();
    let answer = in_mcp_on(ws, "user:alice bob", "graylog");
    let found = &answer["diagnostics"][0];
    assert_eq!(found["code"], "lucene_bare_term", "{answer}");
    assert_eq!(found["severity"], "note", "{answer}");
    let live = &answer["next_actions"][0];
    assert_eq!(live["tool"], "validate_query", "{answer}");
    assert_eq!(live["arguments"]["live"], true, "{answer}");
    assert_eq!(live["arguments"]["platform"], "graylog", "{answer}");
}

#[test]
fn a_plan_lists_a_case_with_a_level_of_its_own_and_judges_the_file_once() {
    // The levels of `code` in the block of `platform`.
    let levels = |report: &Value, platform: &str, code: &str| -> Vec<String> {
        let blocks = report["blocks"].as_array().unwrap();
        let block = blocks
            .iter()
            .find(|block| block["platform"] == platform)
            .unwrap();
        let lints = block["lints"].as_array().unwrap().iter();
        lints
            .filter(|lint| lint["code"] == code)
            .map(|lint| lint["level"].as_str().unwrap().to_owned())
            .collect()
    };
    let scratch = workspace(
        "[[overrides]]\nname = \"names\"\nconditions = { platforms = [\"sentinel\"] }\n\
         codes = { filename_mismatch = \"off\" }\n",
    );
    let ws = scratch.path();
    with_block(ws, GRAYLOG);
    let (_, report) = lint(ws, &["--plan", RULE]);
    // The note case is listed after the lint's own level, a lint with one level once.
    assert_eq!(
        levels(&report, "graylog", "lucene_bare_term"),
        ["warning", "info"]
    );
    assert_eq!(levels(&report, "sentinel", CODE), ["warning"]);
    // A file name is the whole object's, in the part of every block.
    for platform in ["sentinel", "graylog"] {
        let own = levels(&report, platform, "filename_mismatch");
        assert_eq!(own, ["off"], "{platform}");
        // ECS is Elastic's.
        assert!(levels(&report, platform, "ecs_unknown_field").is_empty());
    }
    write(ws, LINT, "[codes]\nlucene_bare_term = \"error\"\n");
    let (_, report) = lint(ws, &["--plan", RULE]);
    assert_eq!(levels(&report, "graylog", "lucene_bare_term"), ["error"]);
}

#[test]
fn an_advisory_is_shown_and_never_fails_strict() {
    let scratch = workspace(&format!(
        "[codes]\n{CODE} = \"advisory\"\nhygiene = \"off\"\n"
    ));
    let ws = scratch.path();
    let ran = Cli::at(ws).run(&["lint", "--strict"]);
    assert_eq!(ran.code, 0, "{}{}", ran.stdout, ran.stderr);
    let shown = format!("{}{}", ran.stdout, ran.stderr);
    assert!(shown.contains(&format!("advisory[{CODE}]")), "{shown}");
    assert!(shown.contains("1 finding in 1 file"), "{shown}");
    let (code, report) = lint(ws, &["--strict"]);
    assert_eq!((code, &report["summary"]["advisories"]), (0, &json!(1)));

    let sarif = ws.join("lint.sarif");
    Cli::at(ws).run(&["lint", "--format", "sarif", "--output", "lint.sarif"]);
    let sarif: Value = serde_json::from_str(&std::fs::read_to_string(sarif).unwrap()).unwrap();
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    let result = results
        .iter()
        .find(|result| result["ruleId"] == CODE)
        .unwrap();
    assert_eq!(result["level"], "note");
    assert_eq!(result["properties"]["opentide.level"], "advisory");

    let annotated = Cli::at(ws).env("GITHUB_ACTIONS", "true").run(&["lint"]);
    let lines = format!("{}{}", annotated.stdout, annotated.stderr);
    assert!(
        lines
            .lines()
            .any(|line| line.starts_with("::warning ") && line.contains(CODE)),
        "{lines}"
    );
}

#[test]
fn an_override_on_what_a_query_does_is_said_to_be_skipped() {
    let scratch = workspace(
        "[[overrides]]\nname = \"joins\"\nconditions = { uses = [\"join\"] }\ncodes = { performance = \"off\" }\n",
    );
    let ws = scratch.path();
    let (_, report) = lint(ws, &[]);
    let skipped = &report["skipped"];
    assert_eq!(skipped[0]["name"], "joins", "{report}");
    assert_eq!(skipped[0]["codes"], json!(["performance"]));
    let line = "skipped: override joins (performance): ";
    assert!(
        Cli::at(ws)
            .run(&["--verbose", "lint"])
            .stdout
            .contains(line)
    );
    assert!(!Cli::at(ws).run(&["lint"]).stdout.contains(line));
}

/// `lint` asks no tenant, so it says of `query_slow_measured` what it could
/// not judge: once without a `max_runtime`, else once a platform.
#[test]
fn a_lint_that_needs_a_tenant_is_said_to_be_skipped() {
    let slow = |ws: &Path| -> Vec<Value> {
        let (code, report) = lint(ws, &[]);
        assert_eq!(code, 0, "{report}");
        let skipped = report["skipped"].as_array().unwrap().clone();
        let of = |entry: &Value| entry["codes"] == json!(["query_slow_measured"]);
        skipped.into_iter().filter(of).collect()
    };
    let scratch = workspace("");
    assert_eq!(
        slow(scratch.path()),
        [json!({
            "codes": ["query_slow_measured"],
            "needs": "max_runtime",
            "reason": "`[queries] max_runtime` is not set in lint.toml, so no run is too long",
        })]
    );
    let scratch = workspace("[queries]\nmax_runtime = \"30s\"\n");
    let ws = scratch.path();
    let reason = "`opentide validate query --live` and `opentide backtest` compare each run they \
                  measure with `max_runtime`";
    assert_eq!(
        slow(ws),
        [json!({
            "codes": ["query_slow_measured"],
            "platform": "sentinel",
            "needs": "tenant",
            "reason": reason,
            "blocks": 1,
        })]
    );
    let line = format!("skipped: query_slow_measured on sentinel: {reason}\n");
    let said = Cli::at(ws).run(&["--verbose", "lint"]).stdout;
    assert!(said.contains(&line), "{said}");
    for off in [
        "[codes]\nquery_slow_measured = \"off\"\n",
        "[queries]\nenabled = false\n",
    ] {
        assert!(slow(workspace(off).path()).is_empty(), "{off}");
    }
}

#[test]
fn the_plan_says_the_level_of_each_lint_and_why() {
    let scratch = workspace(&format!(
        "[metadata]\nenabled = false\n\n[codes]\nperformance = \"advisory\"\n\n[[overrides]]\nname = \"severe\"\n\
         conditions = {{ severity = [\"High\"] }}\ncodes = {{ {CODE} = \"error\" }}\nallow = false\n"
    ));
    let ws = scratch.path();
    let ran = Cli::at(ws).run(&["lint", "--plan", RULE]);
    assert_eq!(ran.code, 0, "{}", ran.stderr);
    let text = ran.stdout;
    assert!(
        text.contains("Encoded PowerShell on sentinel (High, PRODUCTION)\n"),
        "{text}"
    );
    let row = |code: &str| {
        let row = text
            .lines()
            .find(|line| line.split_whitespace().next() == Some(code));
        row.map(|row| row.split_whitespace().skip(1).collect::<Vec<_>>().join(" "))
    };
    assert_eq!(
        row(CODE).unwrap(),
        "error override severe, no allow comments"
    );
    assert_eq!(
        row("kql_join_summarize_before_project").unwrap(),
        "advisory [codes] performance"
    );
    assert_eq!(row("filename_mismatch").unwrap(), "warning default");
    // One that a tenant's answer is judged by.
    assert_eq!(
        row("query_slow_measured").unwrap(),
        "advisory [codes] performance"
    );
    assert_eq!(
        row("metadata_recommended").unwrap(),
        "off [metadata] enabled"
    );
    // Another platform's, another language's, and one that is not built yet.
    for code in [
        "sysdig_source",
        "spl_wildcard",
        "lookback_zero",
        "rule_tests_missing",
    ] {
        assert_eq!(row(code), None, "{code}");
    }

    let (_, report) = lint(ws, &["--plan", RULE]);
    let data = &report;
    assert_eq!(data["path"], RULE);
    assert_eq!(data["kind"], "rule");
    let block = &data["blocks"][0];
    assert_eq!(block["platform"], "sentinel");
    assert_eq!(block["tenants"], json!(["live"]));

    // An object without a block has the lints of a whole object.
    let ran = Cli::at(ws).run(&["lint", "--plan", OBJECTIVE]);
    assert!(
        ran.stdout.starts_with("Scripts (objective)\n"),
        "{}",
        ran.stdout
    );
    assert!(ran.stdout.contains("filename_mismatch"));
    assert!(!ran.stdout.contains(CODE));
}

#[test]
fn a_plan_needs_an_object_and_a_lint_toml_that_loads() {
    let scratch = workspace("");
    let ws = scratch.path();
    let (code, report) = lint(ws, &["--plan", "objects/rules/none.yaml"]);
    assert_eq!(code, 1);
    assert!(
        report
            .to_string()
            .contains("is no object file of the workspace"),
        "{report}"
    );
    write(ws, LINT, "[codes]\nperformance = \"loud\"\n");
    for args in [&["--plan", RULE][..], &[]] {
        let (code, report) = lint(ws, args);
        assert_eq!(code, 2, "{report}");
        assert_eq!(report["failure"]["code"], "lint_invalid_value", "{report}");
    }
    assert_eq!(
        Cli::at(ws).run(&["lint", "--plan", RULE, "--strict"]).code,
        2
    );
}

#[test]
fn validate_reports_every_fault_of_lint_toml_at_its_place() {
    let scratch = workspace(
        "[codes]\nnope_nope_nope = \"off\"\nperformance = \"loud\"\nkql_parse_error = \"off\"\n",
    );
    let ws = scratch.path();
    let ran = Cli::at(ws).run(&["--json", "validate", "--check", "configuration"]);
    let report = ran.json();
    assert_eq!(ran.code, 1, "{report}");
    let text = report.to_string();
    for code in [
        "lint_unknown_code",
        "lint_invalid_value",
        "lint_code_without_effect",
    ] {
        assert!(text.contains(code), "{code}: {report}");
    }
    // A file that is not TOML stops every command, with the file's own code.
    write(ws, LINT, "[codes\n");
    let ran = Cli::at(ws).run(&["--json", "lint"]);
    assert_eq!(ran.json()["failure"]["code"], "lint_invalid_value");
}

/// Every code `opentide explain` has is in exactly one half of the catalogue: a
/// lint, or one only `validate` reports. A retired code is in neither, and a
/// code that a lint reports is a lint's.
#[test]
fn every_code_is_in_one_half_of_the_catalogue() {
    use opentide_schema::configuration::lints::CATALOGUE;
    let mut wrong = Vec::new();
    for rule in opentide_cli::explain::rule_catalogue().rules {
        let lint = CATALOGUE.lint(&rule.code).is_some();
        let validate = CATALOGUE.validate_only.contains(&rule.code);
        if (lint, validate) == (rule.retired, rule.retired) || (lint && validate) {
            wrong.push((rule.code, rule.retired, lint, validate));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// Two rules that run the same query are one finding where they share a tenant
/// (#5137): the routing of a deploy says where, `strategies` and all.
#[test]
fn two_rules_with_one_query_are_a_copy_on_a_tenant_they_share() {
    let scratch = readers("", "SecurityEvent");
    let ws = scratch.path();
    let on = |status: &str, tenants: &str| {
        for path in [RULE, COPY] {
            let text = std::fs::read_to_string(ws.join(path)).unwrap();
            let (head, tail) = text.split_once("  sentinel:\n").unwrap();
            let query = tail.split_once("    query:").unwrap().1;
            let block = if path == RULE {
                "    enabled: true\n    status: PRODUCTION\n".to_owned()
            } else {
                format!("    enabled: true\n    status: {status}\n    tenants: {tenants}\n")
            };
            write(
                ws,
                path,
                &format!("{head}  sentinel:\n{block}    query:{query}"),
            );
        }
        all_of(ws, "query_copied", &[])
    };
    let found = on("PRODUCTION", "[]");
    let [finding] = found.as_slice() else {
        panic!("{found:?}")
    };
    assert_eq!(finding["severity"], "warning");
    assert_eq!(finding["check"], "queries");
    assert_eq!(finding["path"], COPY.min(RULE));
    assert_eq!(
        finding["field_path"],
        json!(["configurations", "sentinel", "query"])
    );
    assert_eq!(
        finding["message"],
        "another rule runs the same query on Microsoft Sentinel: the alerts come twice, or a copy was not changed"
    );
    assert_eq!(
        finding["help"],
        "fix the copy, or keep one of the rules (https://opentide.org/docs/cli/lint-rules/query_copied/)"
    );
    let mut both = vec![COPY, RULE];
    both.sort_unstable();
    assert_eq!(paths(finding), both);
    // Under `--file` it is compared with the rule that is not selected.
    assert_eq!(all_of(ws, "query_copied", &["--file", RULE]).len(), 1);
    // On another tenant, on one it does not reach, and on one that is unknown.
    assert!(on("PRODUCTION", "[lab]").is_empty());
    assert!(on("STAGING", "[]").is_empty());
    assert!(on("PRODUCTION", "[elsewhere]").is_empty());
    // A rule that is switched off or removed runs nowhere.
    for status in ["DISABLED", "REMOVED"] {
        assert!(on(status, "[]").is_empty(), "{status}");
    }
    // Without a configured tenant, a block is where it says.
    write(
        ws,
        ".opentide/configurations/platforms/sentinel.toml",
        "[platform]\nenabled = true\n",
    );
    assert_eq!(on("PRODUCTION", "[elsewhere]").len(), 1);
    assert!(on("DISABLED", "[]").is_empty());
}
