//! `# opentide:allow <code> -- <reason>` wherever a finding is shown
//! (`specs/linting.md`, "Allow comments", #5135): `opentide lint`, its JSON and
//! SARIF, the editor, `--fix`, and the payload a deploy sends, which no comment
//! is part of.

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
use opentide_core::LanguageId;
use opentide_lsp::server::ObjectFindings;
use serde_json::{Value, json};

const RULE: &str = "objects/rules/encoded-powershell.yaml";
const LINT: &str = ".opentide/configurations/lint.toml";
const CODE: &str = "kql_unscoped_search";
/// The lints the rule has besides [`CODE`] are not what these tests are about.
const QUIET: &str = "[metadata]\nenabled = false\n\n[recommended]\nenabled = false\n";

fn write(ws: &Path, path: &str, text: &str) {
    let file = ws.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// A Sentinel rule with one lint, on line 16, and `comment` on the key of its
/// query, on line 15.
fn rule(comment: &str) -> String {
    format!(
        "name: Encoded PowerShell\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: a@b.c\n\
         response:\n  alert_severity: High\n\
         configurations:\n  sentinel:\n    status: PRODUCTION\n    query: |{comment}\n      \
         search \"powershell\"\n      | where TimeGenerated > ago(1h)\n"
    )
}

fn workspace(lint: &str, comment: &str) -> tempfile::TempDir {
    let scratch = tempfile::tempdir().unwrap();
    let ws = scratch.path();
    write(ws, LINT, lint);
    write(
        ws,
        ".opentide/configurations/platforms/sentinel.toml",
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"live\"\nstrategies = [\"ALWAYS\"]\n",
    );
    write(ws, RULE, &rule(comment));
    scratch
}

fn lint(ws: &Path, args: &[&str]) -> (i32, Value) {
    let line: Vec<&str> = ["--json", "lint"].iter().chain(args).copied().collect();
    let ran = Cli::at(ws).run(&line);
    (ran.code, ran.json())
}

/// Each finding's code and line, of a list of `lint --json`.
fn places(findings: &Value) -> Vec<(String, u64)> {
    let findings = findings.as_array().unwrap().iter();
    findings
        .map(|found| {
            (
                found["code"].as_str().unwrap().to_owned(),
                found["line"].as_u64().unwrap(),
            )
        })
        .collect()
}

/// What the editor shows on the rule: each finding's code and line.
fn in_editor(ws: &Path) -> Vec<(String, u64)> {
    let text = std::fs::read_to_string(ws.join(RULE)).unwrap();
    let request = AnalyzeRequest {
        uri: "file:///it".to_owned(),
        language: LanguageId::TideYaml,
        text: text.clone(),
    };
    let analysis = opentide_analysis::analyze(&MemoryWorkspace::default(), request).diagnostics;
    let mut found: Vec<(String, u64)> = ObjectFindings::validate(ws)
        .for_file(&ws.join(RULE), &text, &analysis)
        .into_iter()
        .filter(|found| found.code == CODE || found.code.starts_with("allow_"))
        .map(|found| (found.code, u64::from(found.range.start.line) + 1))
        .collect();
    found.sort();
    found
}

fn own(places: &[(&str, u64)]) -> Vec<(String, u64)> {
    places
        .iter()
        .map(|(code, line)| ((*code).to_owned(), *line))
        .collect()
}

#[test]
fn a_comment_does_the_same_in_the_report_and_in_the_editor() {
    let reason = "one table holds it";
    for (setting, comment, reported, allowed) in [
        ("", String::new(), vec![(CODE, 16)], vec![]),
        (
            "",
            format!(" # opentide:allow {CODE} -- {reason}"),
            vec![],
            vec![(CODE, 16)],
        ),
        (
            "",
            format!(" # opentide:allow {CODE}"),
            vec![("allow_reason_missing", 15), (CODE, 16)],
            vec![],
        ),
        (
            "",
            format!(" # opentide:allow kql_unscoped_serch -- {reason}"),
            vec![("allow_code_unknown", 15), (CODE, 16)],
            vec![],
        ),
        (
            "",
            format!(" # opentide:allow {CODE}, kql_join_summarize_before_project -- {reason}"),
            vec![("allow_unused", 15)],
            vec![(CODE, 16)],
        ),
        // Raised to an error, it is a lint still.
        (
            "[codes]\nkql_unscoped_search = \"error\"\n",
            format!(" # opentide:allow {CODE} -- {reason}"),
            vec![],
            vec![(CODE, 16)],
        ),
        // Off, so nobody looked for it.
        (
            "[codes]\nkql_join_summarize_before_project = \"off\"\n",
            format!(" # opentide:allow {CODE}, kql_join_summarize_before_project -- {reason}"),
            vec![],
            vec![(CODE, 16)],
        ),
        // The lints of the comments are lints too.
        (
            "[codes]\nallow_unused = \"off\"\n",
            format!(" # opentide:allow {CODE}, kql_join_summarize_before_project -- {reason}"),
            vec![],
            vec![(CODE, 16)],
        ),
        (
            "[rules]\nenabled = false\n",
            format!(" # opentide:allow {CODE}"),
            vec![(CODE, 16)],
            vec![],
        ),
        // `allow = false`: the comment is no use, and is not called unused.
        (
            "[[overrides]]\nname = \"strict\"\nconditions = { platforms = [\"sentinel\"] }\ncodes = { kql_unscoped_search = \"warning\" }\nallow = false\n",
            format!(" # opentide:allow {CODE} -- {reason}"),
            vec![(CODE, 16)],
            vec![],
        ),
    ] {
        let scratch = workspace(&format!("{QUIET}\n{setting}"), &comment);
        let ws = scratch.path();
        let (_, report) = lint(ws, &[]);
        let mut found = places(&report["findings"]);
        found.sort();
        assert_eq!(found, own(&reported), "{setting}{comment}");
        assert_eq!(
            places(&report["allowed"]),
            own(&allowed),
            "{setting}{comment}"
        );
        assert_eq!(report["summary"]["allowed"], allowed.len(), "{comment}");
        assert_eq!(in_editor(ws), own(&reported), "{setting}{comment}");
    }
}

/// Most lints do not judge a query that does not parse: its comments are kept
/// while the author is at work. Those on the rest of the rule are judged.
#[test]
fn a_query_with_an_error_leaves_the_comments_on_it_alone() {
    let scratch = workspace(QUIET, "");
    let ws = scratch.path();
    let comment = " # opentide:allow kql_join_summarize_before_project -- the next hunt needs it";
    let sound = rule(comment);
    let broken = sound.replacen("ago(1h)", "ago(1h) and and (", 1);
    let on_name = broken.replacen(
        "name: Encoded PowerShell",
        "name: Encoded PowerShell # opentide:allow filename_mismatch -- why",
        1,
    );
    for (text, expected) in [
        (sound, vec![("allow_unused", 15)]),
        (broken, vec![]),
        (on_name, vec![("allow_unused", 1)]),
    ] {
        write(ws, RULE, &text);
        let mut found = places(&lint(ws, &[]).1["findings"]);
        found.retain(|(code, _)| code != CODE);
        assert_eq!(found, own(&expected), "{text}");
        let mut shown = in_editor(ws);
        shown.retain(|(code, _)| code != CODE);
        assert_eq!(shown, own(&expected), "{text}");
    }
}

#[test]
fn an_allowed_finding_is_listed_with_its_reason_and_fails_nothing() {
    let scratch = workspace(
        QUIET,
        &format!(" # opentide:allow {CODE} -- one table holds it"),
    );
    let ws = scratch.path();
    let (code, report) = lint(ws, &["--strict"]);
    assert_eq!((code, &report["count"]), (0, &json!(0)), "{report}");
    let entry = &report["allowed"][0];
    assert_eq!(entry["code"], CODE);
    assert_eq!(entry["path"], RULE);
    assert_eq!(entry["reason"], "one table holds it");
    assert_eq!(entry["comment_line"], 15);

    let shown = Cli::at(ws).run(&["lint"]);
    let text = format!("{}{}", shown.stdout, shown.stderr);
    assert!(text.contains("1 file clean · 1 allowed"), "{text}");
    assert!(!text.contains("one table holds it"), "{text}");
    let line = format!("allowed: {CODE} at {RULE}:15: one table holds it\n");
    let shown = Cli::at(ws).run(&["--verbose", "lint"]).stdout;
    assert!(shown.contains(&line), "{shown}");
}

#[test]
fn sarif_lists_an_allowed_finding_as_suppressed_and_no_other_report_does() {
    let scratch = workspace(
        QUIET,
        &format!(" # opentide:allow {CODE} -- one table holds it"),
    );
    let ws = scratch.path();
    let report = |format: &str| -> Value {
        let ran = Cli::at(ws).run(&["lint", "--format", format]);
        serde_json::from_str(&ran.stdout).unwrap()
    };
    let sarif = report("sarif");
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    assert_eq!(results.len(), 1, "{results:#?}");
    assert_eq!(results[0]["ruleId"], CODE);
    assert_eq!(
        results[0]["suppressions"],
        json!([{"kind": "inSource", "justification": "one table holds it"}])
    );
    assert_eq!(report("codequality"), json!([]));
    let annotated = Cli::at(ws).env("GITHUB_ACTIONS", "true").run(&["lint"]);
    let lines = format!("{}{}", annotated.stdout, annotated.stderr);
    assert!(!lines.contains(CODE), "{lines}");

    // A finding that is reported has none.
    write(ws, RULE, &rule(""));
    let sarif = report("sarif");
    let result = &sarif["runs"][0]["results"][0];
    assert_eq!(result["ruleId"], CODE);
    assert_eq!(result.get("suppressions"), None);
}

#[test]
fn a_check_that_did_not_run_leaves_its_comments_alone() {
    let scratch = workspace(
        QUIET,
        " # opentide:allow kql_join_summarize_before_project -- why",
    );
    let ws = scratch.path();
    let codes = |args: &[&str]| places(&lint(ws, args).1["findings"]);
    assert_eq!(codes(&["--check", "rules"]), []);
    assert_eq!(
        codes(&["--check", "rules", "--check", "queries"]),
        own(&[(CODE, 16), ("allow_unused", 15)])
    );
    assert_eq!(codes(&["--check", "queries"]), own(&[(CODE, 16)]));
}

#[test]
fn fix_does_not_rename_a_file_whose_name_a_comment_allows() {
    let scratch = workspace(QUIET, "");
    let ws = scratch.path();
    let named = rule("").replacen(
        "name: Encoded PowerShell",
        "name: Another name # opentide:allow filename_mismatch -- linked from the wiki",
        1,
    );
    write(ws, RULE, &named);
    let (_, report) = lint(ws, &["--fix"]);
    assert_eq!(report["fixed"], 0);
    assert_eq!(places(&report["allowed"]), own(&[("filename_mismatch", 1)]));
    assert!(ws.join(RULE).is_file());
}
