//! Offline `validate query` (UC-3.5b, #927) beyond its recorded cases:
//! query files, the scoping flags and their refusals, files that cannot be
//! read, `--queries warn` and `--strict`, the options handed down from
//! `validate`, the load-error log lines and `--live`'s hand-back. Each runs
//! in-process on a copy of the tide corpus (`common/replay.rs`).

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken fixture is a failure"
)]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/replay.rs"]
mod replay;

use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use opentide_cli::env::Env;
use opentide_cli::logging::Sink;
use opentide_cli::{Host, run};
use serde_json::Value;

const SENTINEL_RULE: &str = "objects/rules/rule-0001-sentinel-kql.yaml";
const SENTINEL_UUID: &str = "00000000-0000-4000-8003-000000000001";

/// A copy of the tide corpus; the directory that holds it and the workspace.
fn corpus() -> (tempfile::TempDir, PathBuf) {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    replay::fixture("tide-corpus", &ws);
    (scratch, ws)
}

/// What a run printed: exit code, stdout and stderr (log lines included).
struct Ran {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Ran {
    fn json(&self) -> Value {
        serde_json::from_str(&self.stdout).unwrap_or_else(|_| panic!("{}", self.stdout))
    }
}

/// Runs `opentide <words>` from `cwd` with `extra` variables.
fn opentide(cwd: &Path, words: &[&str], extra: &[(&str, &str)]) -> Ran {
    let log = replay::Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(log.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(cwd.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = words.iter().map(|word| (*word).to_owned()).collect();
    let home = cwd.with_file_name("home");
    std::fs::create_dir_all(&home).unwrap();
    let mut pairs = isolate::env().to_vec();
    pairs.push(("HOME".to_owned(), home.display().to_string()));
    pairs.extend(
        extra
            .iter()
            .map(|(key, value)| ((*key).to_owned(), (*value).to_owned())),
    );
    let env = Env::from_pairs(pairs);
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run(&argv, &env, &host, &mut out, &mut err);
    let mut stderr = String::from_utf8(err).unwrap();
    stderr.push_str(&String::from_utf8(log.0.lock().unwrap().clone()).unwrap());
    Ran {
        code,
        stdout: String::from_utf8(out).unwrap(),
        stderr,
    }
}

fn failure_code(document: &Value) -> &str {
    document["failure"]["code"].as_str().unwrap()
}

#[test]
fn a_query_file_is_checked_in_the_language_of_its_extension() {
    let (_scratch, ws) = corpus();
    std::fs::write(
        ws.join("hunt.KQL"),
        "SecurityEvent\n| where EventID == 4625\n",
    )
    .unwrap();
    std::fs::write(ws.join("broken.spl"), "index=main | stats count by\n").unwrap();
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--file",
            "hunt.KQL",
            "--file",
            "broken.spl",
        ],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(failure_code(&document), "issues_found");
    assert_eq!(document["scope"], "selected");
    assert_eq!(document["queries_validated"], 2);
    let queries = document["queries"].as_array().unwrap();
    assert_eq!(queries[0]["path"], "hunt.KQL");
    assert_eq!(queries[0]["language"], "kql");
    assert_eq!(queries[0]["platform"], Value::Null);
    assert_eq!(queries[0]["field_path"], serde_json::json!([]));
    assert_eq!(
        (queries[0]["line"].clone(), queries[0]["column"].clone()),
        (1.into(), 1.into())
    );
    assert_eq!(queries[1]["language"], "spl");
    assert!(queries[1]["errors"].as_u64().unwrap() > 0);
    // No platform is named, so none is listed.
    assert_eq!(document["platforms"], serde_json::json!([]));
    let diagnostics = document["diagnostics"].as_array().unwrap();
    assert!(diagnostics.iter().all(|item| item["path"] == "broken.spl"));
    assert_eq!(
        document["next_actions"][1]["command"],
        "opentide --json validate query --file hunt.KQL --file broken.spl"
    );
    // Query files alone read no rule: no object file is loaded or logged.
    assert!(ran.stderr.is_empty(), "{}", ran.stderr);
}

/// The query inside ES|QL's `KQL("…")` and `QSTR("…")` is checked too (#4475): an error of either
/// fails the file at its place in the string.
#[test]
fn the_query_inside_kql_and_qstr_is_checked() {
    let (_scratch, ws) = corpus();
    let path = ws.join("inner.esql");
    for (query, code) in [
        ("KQL(\"a:1 and (b:2 or c:3)\")", None),
        ("KQL(\"a:1 and (b:2 or c:3\")", Some("kuery_parse_error")),
        ("QSTR(\"a:1 AND (b:2 OR c:3)\")", None),
        ("QSTR(\"a:1 AND (b:2 OR c:3\")", Some("lucene_parse_error")),
    ] {
        std::fs::write(&path, format!("FROM i METADATA _id\n| WHERE {query}\n")).unwrap();
        let ran = opentide(
            &ws,
            &["validate", "query", "--file", "inner.esql", "--json"],
            &[],
        );
        assert_eq!(
            ran.code,
            i32::from(code.is_some()),
            "{query}: {}",
            ran.stdout
        );
        if let Some(code) = code {
            let document = ran.json();
            let found = document["diagnostics"].as_array().unwrap();
            assert!(
                found.iter().any(|d| d["code"] == code && d["line"] == 2),
                "{query}: {}",
                ran.stdout
            );
        }
    }
}

#[test]
fn a_platform_s_profile_applies_to_its_query_files_and_others_are_refused() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("a.kql"), "DeviceProcessEvents | take 1\n").unwrap();
    std::fs::write(ws.join("b.spl"), "index=main\n").unwrap();
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "microsoft_defender",
            "--file",
            "a.kql",
        ],
        &[],
    );
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    assert_eq!(
        ran.json()["platforms"],
        serde_json::json!(["microsoft_defender"])
    );
    let refused = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "sentinel",
            "--file",
            "b.spl",
        ],
        &[],
    );
    let document = refused.json();
    assert_eq!(refused.code, 2);
    assert_eq!(failure_code(&document), "usage_error");
    assert_eq!(document["failure"]["argument"], "--file");
    assert_eq!(
        document["message"],
        "--platform sentinel checks kql: not b.spl (spl)"
    );
    assert_eq!(document["mode"], "offline");
}

#[test]
fn a_missing_or_empty_query_file_is_refused_or_fails() {
    let (_scratch, ws) = corpus();
    let missing = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "nope.kql"],
        &[],
    );
    let document = missing.json();
    assert_eq!(missing.code, 2);
    assert_eq!(failure_code(&document), "usage_error");
    assert_eq!(document["unmatched"], serde_json::json!(["nope.kql"]));
    std::fs::write(ws.join("empty.esql"), "  \n").unwrap();
    std::fs::write(ws.join("latin.eql"), b"process where \xe9\n").unwrap();
    let unreadable = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--file",
            "empty.esql",
            "--file",
            "latin.eql",
        ],
        &[],
    );
    let document = unreadable.json();
    assert_eq!(unreadable.code, 1);
    assert_eq!(failure_code(&document), "command_failed");
    let message = document["message"].as_str().unwrap();
    assert!(message.starts_with("Cannot check empty.esql: it holds no query; latin.eql: "));
    assert!(message.contains("not UTF-8"), "{message}");
}

#[test]
fn rule_files_are_selected_by_file_and_uuid() {
    let (_scratch, ws) = corpus();
    let by_uuid = opentide(
        &ws,
        &["--json", "validate", "query", "--uuid", SENTINEL_UUID],
        &[],
    );
    let document = by_uuid.json();
    assert_eq!(by_uuid.code, 0, "{}", by_uuid.stdout);
    assert_eq!(document["scope"], "selected");
    assert_eq!(document["queries"][0]["path"], SENTINEL_RULE);
    assert_eq!(document["queries_validated"], 1);
    let unmatched = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--file",
            "nothing.yaml",
            "--uuid",
            "abc",
        ],
        &[],
    );
    let document = unmatched.json();
    assert_eq!(unmatched.code, 1);
    assert_eq!(failure_code(&document), "command_failed");
    assert_eq!(
        document["unmatched"],
        serde_json::json!(["nothing.yaml", "abc"])
    );
    assert_eq!(
        document["message"],
        "No rule file directly in objects/rules matched: nothing.yaml, abc"
    );
    // A rule with no query of the platform asked for: nothing is checked.
    let skipped = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "splunk",
            "--file",
            SENTINEL_RULE,
        ],
        &[],
    );
    let document = skipped.json();
    assert_eq!(skipped.code, 0);
    assert_eq!(document["status"], "skipped");
    assert_eq!(
        document["message"],
        "No selected rule has a splunk query the engine checks"
    );
    assert_eq!(
        document["summary"],
        serde_json::json!({"queries": 0, "files": 0})
    );
}

#[test]
fn changed_reads_the_diff_and_refuses_a_selection() {
    let (_scratch, ws) = corpus();
    let both = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--changed",
            "--uuid",
            SENTINEL_UUID,
        ],
        &[],
    );
    assert_eq!(both.code, 2);
    assert_eq!(
        both.json()["message"],
        "--changed cannot be combined with --file or --uuid"
    );
    let no_git = opentide(
        &ws,
        &["--json", "validate", "query", "--changed"],
        &[(
            "GIT_CEILING_DIRECTORIES",
            ws.parent().unwrap().to_str().unwrap(),
        )],
    );
    let document = no_git.json();
    assert_eq!(no_git.code, 1, "{}", no_git.stdout);
    assert_eq!(failure_code(&document), "command_failed");
    assert!(
        document["message"]
            .as_str()
            .unwrap()
            .starts_with("--changed needs a git checkout; no .git was found from "),
        "{document}"
    );
}

#[test]
fn queries_warn_reports_rejections_as_warnings_and_strict_fails_on_them() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("bad.kql"), "SecurityEvent | where\n").unwrap();
    let warned = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--file",
            "bad.kql",
            "--queries",
            "warn",
        ],
        &[],
    );
    let document = warned.json();
    assert_eq!(warned.code, 0, "{}", warned.stdout);
    assert_eq!(document["status"], "passed");
    assert_eq!(document["diagnostics"][0]["severity"], "warning");
    assert!(document["summary"]["warnings"].as_u64().unwrap() > 0);
    let plain = opentide(
        &ws,
        &[
            "validate",
            "query",
            "--file",
            "bad.kql",
            "--queries",
            "warn",
        ],
        &[],
    );
    assert!(
        plain
            .stdout
            .contains("--queries warn reports it as a warning"),
        "{}",
        plain.stdout
    );
    assert!(
        plain
            .stdout
            .contains("! 1 warning in 1 file · 1 query checked"),
        "{}",
        plain.stdout
    );
    let strict = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--file",
            "bad.kql",
            "--queries",
            "warn",
            "--strict",
        ],
        &[],
    );
    let document = strict.json();
    assert_eq!(strict.code, 1);
    assert_eq!(failure_code(&document), "issues_found");
    assert_eq!(
        document["next_actions"][1]["command"],
        "opentide --json validate query --file bad.kql --queries warn --strict"
    );
}

#[test]
fn an_unreadable_rule_file_is_a_yaml_parse_finding_and_a_log_line() {
    let (_scratch, ws) = corpus();
    let rules = ws.join("objects/rules");
    std::fs::write(rules.join("rule-0099-broken.yaml"), "name: [unclosed\n").unwrap();
    let ran = opentide(&ws, &["--json", "validate", "query"], &[]);
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    let first = &document["diagnostics"][0];
    assert_eq!(first["code"], "yaml_parse");
    assert_eq!(first["path"], "objects/rules/rule-0099-broken.yaml");
    assert!(
        first["message"]
            .as_str()
            .unwrap()
            .starts_with("cannot check this file's queries: ")
    );
    assert!(first["line"].is_u64() && first["column"].is_u64());
    assert_eq!(
        first["help"],
        "opentide validate reports the file; fix it, then check its queries again"
    );
    // The workspace's load error is logged, as a JSON line in --json.
    let line: Value = serde_json::from_str(ran.stderr.lines().next().unwrap()).unwrap();
    assert_eq!(line["event"], "malformed_object_yaml");
    assert_eq!(line["level"], "error");
    assert_eq!(line["path"], "objects/rules/rule-0099-broken.yaml");
}

#[test]
fn google_secops_sections_and_yaral_files_are_checked_offline() {
    let (_scratch, ws) = corpus();
    let rules = ws.join("objects/rules");
    std::fs::write(
        rules.join("secops.yaml"),
        "name: Secops rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000005ec\n  schema: \
         rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: \
         clear\ndescription: d\nconfigurations:\n  google_secops:\n    status: STAGING\n    \
         events: |\n      $a.metadata.event_type = \"USER_LOGIN\"\n      $b.metadata.event_type \
         = \"USER_LOGIN\"\n    outcome: |\n      $risk_score = 40\n    condition: |\n      $a \
         and $b\n",
    )
    .unwrap();
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--platform", "google_secops"],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    let codes: Vec<&str> = document["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["code"].as_str())
        .collect();
    // Two event variables need a `match`: the assembled rule says so.
    assert!(codes.contains(&"yaral_multi_event_match"), "{codes:?}");
    std::fs::write(
        ws.join("search.yaral"),
        "metadata.event_type = \"USER_LOGIN\"\n",
    )
    .unwrap();
    let file = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "search.yaral"],
        &[],
    );
    assert_eq!(file.code, 0, "{}", file.stdout);
    assert_eq!(file.json()["queries"][0]["language"], "yaral");
    // `.yl2` is YARA-L too, as 0.28.1 reads it.
    std::fs::copy(ws.join("search.yaral"), ws.join("search.yl2")).unwrap();
    let yl2 = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "search.yl2"],
        &[],
    );
    assert_eq!(yl2.code, 0, "{}", yl2.stdout);
    assert_eq!(yl2.json()["queries"][0]["language"], "yaral");
}

/// A rule name or `meta` key deploy cannot write fails `validate query`, and
/// `validate`, with the block's own code and no parse error beside it (#4676).
#[test]
fn a_bad_google_secops_header_is_one_finding_in_both_commands() {
    let (_scratch, ws) = corpus();
    let file = ws.join("objects/rules/secops.yaml");
    for (header, code) in [
        ("name: not a name 1!", "google_secops_rule_name"),
        ("meta: {bad key: x}", "google_secops_meta_key"),
    ] {
        std::fs::write(
            &file,
            format!(
                "name: Secops rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000005ec\n  \
                 schema: rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: \
                 2026-01-02\n  tlp: clear\ndescription: d\nconfigurations:\n  google_secops:\n    \
                 status: STAGING\n    {header}\n    events: |\n      $a.metadata.event_type = \
                 \"USER_LOGIN\"\n    outcome: |\n      $risk_score = 40\n    condition: |\n      \
                 $a\n"
            ),
        )
        .unwrap();
        let path = file.to_str().unwrap();
        for words in [
            &["--json", "validate", "query", "--file", path][..],
            &["--json", "validate"][..],
        ] {
            let ran = opentide(&ws, words, &[]);
            assert_eq!(ran.code, 1, "{words:?}: {}", ran.stdout);
            assert!(ran.stdout.contains(code), "{words:?}: {}", ran.stdout);
            assert!(
                !ran.stdout.contains("yaral_parse_error"),
                "{words:?}: {}",
                ran.stdout
            );
        }
    }
}

#[test]
fn exabeam_sequences_and_exabeam_files_are_checked_offline() {
    let (_scratch, ws) = corpus();
    let rules = ws.join("objects/rules");
    std::fs::write(
        rules.join("exabeam.yaml"),
        "name: Exabeam rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000005eb\n  schema: \
         rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: \
         clear\ndescription: d\nconfigurations:\n  exabeam:\n    status: STAGING\n    \
         sequences:\n      - query: SELECT user WHERE activity_type:\"app-login\" GROUP-BY \
         user\n",
    )
    .unwrap();
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--platform", "exabeam"],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(document["mode"], "offline", "{}", ran.stdout);
    let codes: Vec<&str> = document["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["code"].as_str())
        .collect();
    // A sequence filter is a correlation-rule query: Search's SELECT and
    // GROUP-BY are refused there.
    assert_eq!(codes, ["exabeam_advanced_in_rule"], "{}", ran.stdout);
    // A `.exabeam` file is a search, where they are not.
    std::fs::write(
        ws.join("logins.exabeam"),
        "SELECT user, COUNT(*) AS logins WHERE activity_type:\"app-login\" GROUP-BY user\n",
    )
    .unwrap();
    let file = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "logins.exabeam"],
        &[],
    );
    assert_eq!(file.code, 0, "{}", file.stdout);
    assert_eq!(file.json()["queries"][0]["language"], "exabeam");
    // And under `--platform exabeam`: the platform names the dialect, not the
    // profile, so the file is still a search (#1912, ADR 0015 §4).
    std::fs::write(
        ws.join("x.exabeam"),
        "SELECT DISTINCT user, src_ip WHERE vendor:\"Microsoft\"\n",
    )
    .unwrap();
    let under_platform = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "exabeam",
            "--file",
            "x.exabeam",
        ],
        &[],
    );
    assert_eq!(under_platform.code, 0, "{}", under_platform.stdout);
    let document = under_platform.json();
    assert_eq!(document["queries"][0]["language"], "exabeam");
    assert_eq!(document["queries"][0]["platform"], "exabeam");
    assert_eq!(
        document["diagnostics"],
        serde_json::json!([]),
        "{}",
        under_platform.stdout
    );
    // `--position rule` says the query is a sequence filter: checked as the
    // Exabeam block checks one, where Search's operators are refused (#1993).
    let rule = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "exabeam",
            "--position",
            "rule",
            "--file",
            "x.exabeam",
        ],
        &[],
    );
    assert_eq!(rule.code, 1, "{}", rule.stdout);
    let codes: Vec<String> = rule.json()["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["code"].as_str().map(str::to_owned))
        .collect();
    assert_eq!(codes, ["exabeam_advanced_in_rule"], "{}", rule.stdout);
}

/// A rule block is a platform's: `--position rule` without `--platform` is a
/// usage error naming `--platform`, never a search (#1993).
#[test]
fn a_rule_position_without_a_platform_is_a_usage_error() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("x.exabeam"), "SELECT user WHERE vendor:\"x\"\n").unwrap();
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--position",
            "rule",
            "--file",
            "x.exabeam",
        ],
        &[],
    );
    assert_eq!(ran.code, 2, "{}", ran.stdout);
    let document = ran.json();
    assert_eq!(
        document["failure"]["code"], "usage_missing_option",
        "{}",
        ran.stdout
    );
    assert_eq!(
        document["failure"]["argument"], "--platform",
        "{}",
        ran.stdout
    );
}

/// `--position` says where a query file's query will sit: without a query
/// file, or with `--live` (which checks rules, as rules), it would do
/// nothing, so it is refused rather than ignored (#1993).
#[test]
fn a_position_without_a_query_file_or_with_live_is_refused() {
    let (_scratch, ws) = corpus();
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "exabeam",
            "--position",
            "rule",
        ],
        &[],
    );
    assert_eq!(ran.code, 2, "{}", ran.stdout);
    assert_eq!(
        ran.json()["failure"]["argument"],
        "--position",
        "{}",
        ran.stdout
    );
    let live = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--live",
            "--platform",
            "exabeam",
            "--position",
            "rule",
        ],
        &[],
    );
    assert_eq!(live.code, 2, "{}", live.stdout);
    assert_eq!(
        live.json()["failure"]["argument"],
        "--position",
        "{}",
        live.stdout
    );
}

#[test]
fn datadog_queries_and_datadog_files_are_checked_offline() {
    let (_scratch, ws) = corpus();
    let rules = ws.join("objects/rules");
    std::fs::write(
        rules.join("datadog.yaml"),
        "name: Datadog rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000005dd\n  schema: \
         rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: \
         clear\ndescription: d\nconfigurations:\n  datadog:\n    schema: \
         platform::datadog::1.0\n    status: STAGING\n    queries:\n      - query: \
         'service:(web OR api'\n    cases:\n      - condition: a > 0\n",
    )
    .unwrap();
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--platform", "datadog"],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(document["mode"], "offline", "{}", ran.stdout);
    assert_eq!(document["queries"][0]["language"], "datadog");
    assert_eq!(
        document["queries"][0]["field_path"],
        serde_json::json!(["configurations", "datadog", "queries", "0", "query"])
    );
    let codes: Vec<&str> = document["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["code"].as_str())
        .collect();
    assert_eq!(codes, ["datadog_parse_error"], "{}", ran.stdout);
    // A `.datadog` file is a search.
    std::fs::write(ws.join("hunt.datadog"), "*:mimikatz service:web\n").unwrap();
    let file = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "hunt.datadog"],
        &[],
    );
    assert_eq!(file.code, 0, "{}", file.stdout);
    assert_eq!(file.json()["queries"][0]["language"], "datadog");
}

/// #1562: SentinelOne's rule bodies are S1QL 2.0, checked offline: the single-event query and each
/// correlation sub-query of a block (the sub-query's own checks apply there), and a `.s1ql` file. A
/// hunt is a pipeline: `a_sentinel_one_hunt_is_checked_as_powerquery`.
#[test]
fn sentinel_one_rule_bodies_and_s1ql_files_are_checked_offline() {
    let (_scratch, ws) = corpus();
    let rules = ws.join("objects/rules");
    // `validate query` reports a query's errors: the sub-query's length cap applies to a
    // correlation sub-query and only there (the same text as the single-event body passes).
    let long = format!("event.type = '{}'", "x".repeat(8200));
    std::fs::write(
        rules.join("sentinel-one-s1ql.yaml"),
        format!(
            "name: SentinelOne rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000005e1\n  \
             schema: rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
             tlp: clear\ndescription: d\nconfigurations:\n  sentinel_one:\n    status: STAGING\n    \
             condition:\n      type: Single Event\n      single_event:\n        query: \
             \"{long} AND src.process.name = null\"\n      correlation:\n        \
             entity: host\n        match_in_order: false\n        time_window: 1h\n        \
             sub_queries:\n          - query: \"{long}\"\n            matches_required: 1\n"
        ),
    )
    .unwrap();
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--platform", "sentinel_one"],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(document["mode"], "offline", "{}", ran.stdout);
    // The corpus's own SentinelOne rule is clean and checked too.
    let queries: Vec<&Value> = document["queries"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|q| q["path"] == "objects/rules/sentinel-one-s1ql.yaml")
        .collect();
    assert_eq!(queries.len(), 2, "{}", ran.stdout);
    assert!(queries.iter().all(|q| q["language"] == "s1ql"));
    assert_eq!(
        queries[0]["field_path"],
        serde_json::json!([
            "configurations",
            "sentinel_one",
            "condition",
            "single_event",
            "query"
        ])
    );
    let codes: Vec<&str> = document["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["code"].as_str())
        .collect();
    assert_eq!(
        codes,
        ["s1ql_null_comparison", "s1ql_subquery_too_long"],
        "{}",
        ran.stdout
    );
    // A `.s1ql` file is a rule body.
    std::fs::write(ws.join("body.s1ql"), "event.type = 'Login' AND a = null\n").unwrap();
    let file = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "body.s1ql"],
        &[],
    );
    assert_eq!(file.code, 1, "{}", file.stdout);
    assert_eq!(file.json()["queries"][0]["language"], "s1ql");
    // The platform alone names the language of a bare query on the command line.
    std::fs::write(ws.join("clean.s1ql"), "event.type = 'Login'\n").unwrap();
    let clean = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "clean.s1ql"],
        &[],
    );
    assert_eq!(clean.code, 0, "{}", clean.stdout);
}

/// #4106: a hunt of `system: sentinel_one` is a `PowerQuery` pipeline, checked offline by `validate`,
/// `validate query` and `lint` as any other hunt: a stage `SentinelOne` refuses is an error at its
/// place, and one it takes is none, where the same text in a `.s1ql` file is a rule body's pipe.
#[test]
fn a_sentinel_one_hunt_is_checked_as_powerquery() {
    let (_scratch, ws) = corpus();
    let path = ws.join("objects/rules/sentinel-one-hunt.yaml");
    let rule = |hunt: &str| {
        format!(
            "name: SentinelOne hunt\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000005e2\n  \
             schema: rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
             tlp: clear\ndescription: d\nresponse:\n  alert_severity: High\n  procedure:\n    \
             searches:\n      - purpose: Hunt\n        system: sentinel_one\n        \
             query: \"{hunt}\"\nconfigurations:\n  \
             sentinel_one:\n    status: STAGING\n    condition:\n      type: Single Event\n      \
             single_event:\n        query: \"event.type = 'Login'\"\n"
        )
    };
    let query = ["--json", "validate", "query", "--platform", "sentinel_one"];
    let codes = |document: &Value| -> Vec<String> {
        document["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|item| item["code"].as_str().map(str::to_owned))
            .collect()
    };

    let clean = "event.type = 'Login' | group n = count() by src.process.user | sort -n";
    std::fs::write(&path, rule(clean)).unwrap();
    let ran = opentide(&ws, &["--json", "validate"], &[]);
    assert!(!ran.stdout.contains("s1ql_"), "{}", ran.stdout);
    let ran = opentide(&ws, &query, &[]);
    let document = ran.json();
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    let hunt = document["queries"]
        .as_array()
        .unwrap()
        .iter()
        .find(|q| {
            q["path"] == "objects/rules/sentinel-one-hunt.yaml" && q["field_path"][0] == "response"
        })
        .unwrap_or_else(|| panic!("the hunt is not checked: {}", ran.stdout));
    assert_eq!(hunt["language"], "s1ql");

    let refused = "event.type = 'Login' | sort event.time desc | head 5";
    std::fs::write(&path, rule(refused)).unwrap();
    let ran = opentide(&ws, &["--json", "validate"], &[]);
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    for code in ["s1ql_sort_direction", "s1ql_unknown_command"] {
        assert!(ran.stdout.contains(code), "{code}: {}", ran.stdout);
    }
    let ran = opentide(&ws, &query, &[]);
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(
        codes(&ran.json()),
        ["s1ql_sort_direction", "s1ql_unknown_command"],
        "{}",
        ran.stdout
    );

    // A warning of a hunt is lint's.
    std::fs::write(&path, rule("event.type = 'login' | limit 5")).unwrap();
    let ran = opentide(&ws, &["--json", "lint"], &[]);
    assert!(
        ran.stdout.contains("s1ql_event_type_case"),
        "{}",
        ran.stdout
    );

    std::fs::write(ws.join("hunt.s1ql"), format!("{clean}\n")).unwrap();
    let file = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "hunt.s1ql"],
        &[],
    );
    assert_eq!(file.code, 1, "{}", file.stdout);
    assert_eq!(codes(&file.json()), ["s1ql_pipe_in_rule"]);
}

/// #3416: `lint --file` takes a `.datadog` search: its warnings are lint's,
/// at their place in the file, as a search (`*:term` is no warning there, as
/// Logs Search takes it); its errors stay `validate`'s. The file counts as
/// one linted, beside the object files `--file` names.
#[test]
fn lint_reports_a_datadog_search_files_warnings() {
    let (_scratch, ws) = corpus();
    std::fs::write(
        ws.join("hunt.datadog"),
        "*:mimikatz service:web and status:error\n",
    )
    .unwrap();
    std::fs::write(ws.join("broken.datadog"), "service:(web OR api\n").unwrap();
    let ran = opentide(&ws, &["--json", "lint", "--file", "hunt.datadog"], &[]);
    let document = ran.json();
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    let found: Vec<(&str, &str, &str, u64, u64)> = document["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| {
            (
                item["code"].as_str().unwrap(),
                item["severity"].as_str().unwrap(),
                item["path"].as_str().unwrap(),
                item["line"].as_u64().unwrap(),
                item["column"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        found,
        [(
            "datadog_lowercase_operator",
            "warning",
            "hunt.datadog",
            1,
            24
        )],
        "{}",
        ran.stdout
    );
    assert_eq!(document["summary"]["files"], 1);
    assert_eq!(document["scope"], "selected");
    let strict = opentide(
        &ws,
        &["--json", "lint", "--strict", "--file", "hunt.datadog"],
        &[],
    );
    assert_eq!(strict.code, 1, "{}", strict.stdout);
    // An error is validate's: lint passes the file.
    let broken = opentide(&ws, &["--json", "lint", "--file", "broken.datadog"], &[]);
    assert_eq!(broken.code, 0, "{}", broken.stdout);
    assert_eq!(broken.json()["count"], 0, "{}", broken.stdout);
    let missing = opentide(&ws, &["--json", "lint", "--file", "gone.datadog"], &[]);
    assert_eq!(missing.code, 1, "{}", missing.stdout);
    assert_eq!(
        missing.json()["unmatched"],
        serde_json::json!(["gone.datadog"])
    );
}

const SIGMA_RULE: &str = "title: Run key\nid: 6e0b4d40-c1d7-4a0e-9a8b-0d8e1f4d2a11\nstatus: test\n\
    logsource:\n  product: windows\n  category: process_creation\ndetection:\n  selection:\n    \
    Image|endswith: '\\cmd.exe'\n  condition: selection\nlevel: low\n";
const SIGMA_BROKEN: &str = "title: Run key\nlogsource:\n  product: windows\n  category: \
    process_creation\ndetection:\n  selection:\n    Image|endswith: '\\cmd.exe'\n  condition: \
    selection and missing\n";

/// sigma-1.0: a `.sigma` file is Sigma under the standard dialect, with or
/// without a platform that reads Sigma; `.yml` and `.yaml` are Sigma on
/// `--platform harfanglab` alone.
#[test]
fn sigma_files_are_checked_offline_standard_and_under_harfanglab() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("ok.sigma"), SIGMA_RULE).unwrap();
    std::fs::write(ws.join("broken.sigma"), SIGMA_BROKEN).unwrap();
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "ok.sigma"],
        &[],
    );
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    let document = ran.json();
    assert_eq!(document["queries"][0]["language"], "sigma");
    assert_eq!(document["queries"][0]["platform"], Value::Null);
    let broken = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "broken.sigma"],
        &[],
    );
    assert_eq!(broken.code, 1, "{}", broken.stdout);
    let document = broken.json();
    let codes: Vec<&str> = document["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["code"].as_str().unwrap())
        .collect();
    assert!(codes.contains(&"sigma_unknown_identifier"), "{codes:?}");
    // Under HarfangLab, a `.sigma` file and `.yml` and `.yaml` files.
    for name in ["ok.sigma", "ok.yml", "ok.yaml"] {
        std::fs::write(ws.join(name), SIGMA_RULE).unwrap();
        let ran = opentide(
            &ws,
            &[
                "--json",
                "validate",
                "query",
                "--platform",
                "harfanglab",
                "--file",
                name,
            ],
            &[],
        );
        let document = ran.json();
        assert_eq!(
            document["queries"][0]["language"], "sigma",
            "{name}: {}",
            ran.stdout
        );
        assert_eq!(document["queries"][0]["platform"], "harfanglab", "{name}");
        assert_eq!(document["queries"][0]["path"], name);
        assert_eq!(document["platforms"], serde_json::json!(["harfanglab"]));
    }
    std::fs::write(ws.join("broken.yml"), SIGMA_BROKEN).unwrap();
    let yml = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "harfanglab",
            "--file",
            "broken.yml",
        ],
        &[],
    );
    assert_eq!(yml.code, 1, "{}", yml.stdout);
}

/// A value pySigma refuses fails a standalone Sigma file, under both dialects (#4529).
#[test]
fn a_sigma_file_with_a_value_pysigma_refuses_fails() {
    let (_scratch, ws) = corpus();
    for value in [
        "2024-01-31",
        "2024-13-45",
        &"9".repeat(310),
        "!!float '.inf'",
        "!!binary aGk=",
        "!foo x",
    ] {
        let text = format!(
            "title: t\nlogsource:\n  product: windows\n  category: process_creation\ndetection:\n  s:\n    Image: {value}\n  condition: s\n"
        );
        std::fs::write(ws.join("refused.sigma"), text).unwrap();
        for platform in [&[][..], &["--platform", "harfanglab"]] {
            let mut words = vec!["--json", "validate", "query"];
            words.extend(platform);
            words.extend(["--file", "refused.sigma"]);
            let ran = opentide(&ws, &words, &[]);
            assert_eq!(ran.code, 1, "{value}: {}", ran.stdout);
            let document = ran.json();
            let found = document["diagnostics"].as_array().unwrap();
            assert_eq!(found.len(), 1, "{value}: {}", ran.stdout);
            assert_eq!(found[0]["code"], "sigma_attribute_type", "{value}");
        }
    }
}

/// YARA and Sigma are the two languages of HarfangLab, and Sigma belongs to
/// no other platform: a file of another language is refused by name.
#[test]
fn a_platform_refuses_the_query_files_of_languages_it_lacks_sigma_included() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("ok.sigma"), SIGMA_RULE).unwrap();
    std::fs::write(ws.join("a.kql"), "DeviceProcessEvents | take 1\n").unwrap();
    let refused = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "harfanglab",
            "--file",
            "a.kql",
        ],
        &[],
    );
    assert_eq!(refused.code, 2);
    assert_eq!(
        refused.json()["message"],
        "--platform harfanglab checks yara, sigma: not a.kql (kql)"
    );
    // Any other platform refuses a Sigma file by name.
    let other = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "sentinel",
            "--file",
            "ok.sigma",
        ],
        &[],
    );
    assert_eq!(other.code, 2);
    assert_eq!(
        other.json()["message"],
        "--platform sentinel checks kql: not ok.sigma (sigma)"
    );
}

/// `.yml` and `.yaml` are Tide's: no platform and no other platform reads
/// them as queries, and on HarfangLab a Tide object stays a rule.
#[test]
fn yml_and_yaml_are_sigma_on_harfanglab_alone() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("ok.yml"), SIGMA_RULE).unwrap();
    // Without `--platform harfanglab`, `ok.yml` names a rule file, as always:
    // none is there.
    for platform in [None, Some("sentinel")] {
        let mut words = vec!["--json", "validate", "query"];
        if let Some(platform) = platform {
            words.extend(["--platform", platform]);
        }
        words.extend(["--file", "ok.yml"]);
        let ran = opentide(&ws, &words, &[]);
        let document = ran.json();
        assert_eq!(ran.code, 1, "{}", ran.stdout);
        assert_eq!(document["unmatched"], serde_json::json!(["ok.yml"]));
    }
    // On HarfangLab, a Tide rule file is still a rule's, even by a path that
    // a Sigma file could take; a file that is not there is a rule's too.
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "harfanglab",
            "--file",
            SENTINEL_RULE,
        ],
        &[],
    );
    assert_eq!(ran.json()["status"], "skipped", "{}", ran.stdout);
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "harfanglab",
            "--file",
            "gone.yml",
        ],
        &[],
    );
    assert_eq!(ran.json()["unmatched"], serde_json::json!(["gone.yml"]));
}

#[test]
fn bitdefender_signatures_and_yar_files_are_checked_offline_as_yara() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("broken.yar"), "rule A { condition: \n").unwrap();
    let broken = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "bitdefender",
            "--file",
            "broken.yar",
        ],
        &[],
    );
    let document = broken.json();
    assert_eq!(broken.code, 1, "{}", broken.stdout);
    assert_eq!(document["supported"], true);
    assert_eq!(document["mode"], "offline");
    assert_eq!(document["queries"][0]["language"], "yara");
    assert_eq!(document["diagnostics"][0]["code"], "yara_parse_error");
    std::fs::write(ws.join("ok.yara"), "rule A { condition: true }\n").unwrap();
    let valid = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "bitdefender",
            "--file",
            "ok.yara",
        ],
        &[],
    );
    assert_eq!(valid.code, 0, "{}", valid.stdout);
    assert_eq!(valid.json()["queries_validated"], 1);
}

#[test]
fn platforms_the_engine_cannot_parse_are_refused() {
    let (_scratch, ws) = corpus();
    // SentinelOne's rule bodies are S1QL (#1562): it was the one platform the engine parsed
    // nothing of, and `--live` was required. Every built-in platform has an offline language now.
    let offline = opentide(
        &ws,
        &["--json", "validate", "query", "--platform", "sentinel_one"],
        &[],
    );
    assert_eq!(offline.code, 0, "{}", offline.stdout);
    assert_eq!(offline.json()["mode"], "offline");
    assert_eq!(offline.json()["queries"][0]["language"], "s1ql");
    // Every platform's queries are checked offline, on a tenant, or both
    // (as in 0.28.1); `--live` on one checked offline only is unsupported.
    let neither = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "harfanglab",
            "--live",
        ],
        &[],
    );
    let document = neither.json();
    assert_eq!(neither.code, 1);
    assert_eq!(document["supported"], false);
    assert_eq!(document["valid"], Value::Null);
    assert_eq!(
        document["message"],
        "query validation not supported for harfanglab"
    );
}

#[test]
fn live_without_a_platform_is_refused_and_tenant_options_need_it() {
    let (_scratch, ws) = corpus();
    // A live check reads one platform's tenants: a run that names none is
    // refused as opentide 0.23.0 refuses it (UC-4.4c, #834).
    let live = opentide(&ws, &["--json", "validate", "query", "--live"], &[]);
    assert_eq!(live.code, 2);
    assert_eq!(failure_code(&live.json()), "usage_missing_option");
    assert_eq!(live.json()["failure"]["argument"], "--platform");
    assert_eq!(live.json()["mode"], "live");
    assert_eq!(live.json()["supported"], true);
    assert_eq!(
        live.json()["message"],
        "--live checks one platform's tenants: pass --platform"
    );
    // One that names it runs here (UC-4.6): the corpus's Elastic tenant has
    // no credential set.
    let elastic = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--live",
            "--platform",
            "elastic",
        ],
        &[],
    );
    assert_eq!(elastic.code, 1);
    assert_eq!(elastic.json()["mode"], "live");
    assert!(
        elastic.json()["message"]
            .as_str()
            .unwrap()
            .starts_with("Elastic credentials are unset")
    );
    for (flag, value) in [
        ("--strategy", Some("PREVIEW")),
        ("--wide", None),
        ("--check-timeout", Some("5")),
    ] {
        let mut words = vec!["--json", "validate", "query", flag];
        words.extend(value);
        let refused = opentide(&ws, &words, &[]);
        assert_eq!(refused.code, 2, "{flag}");
        assert_eq!(refused.json()["failure"]["argument"], flag);
    }
    let off = opentide(
        &ws,
        &["--json", "validate", "query", "--queries", "off"],
        &[],
    );
    assert_eq!(off.code, 2);
    assert_eq!(failure_code(&off.json()), "usage_error");
}

#[test]
fn options_typed_before_query_are_its_own_or_refused() {
    let (_scratch, ws) = corpus();
    let handed = opentide(
        &ws,
        &["--json", "validate", "--uuid", SENTINEL_UUID, "query"],
        &[],
    );
    assert_eq!(handed.code, 0, "{}", handed.stdout);
    assert_eq!(handed.json()["queries_validated"], 1);
    let refused = opentide(&ws, &["--json", "validate", "--fix", "query"], &[]);
    let document = refused.json();
    assert_eq!(refused.code, 2);
    assert_eq!(failure_code(&document), "usage_invalid_value");
    assert_eq!(
        document["message"],
        "--fix configures `opentide validate` itself and would be ignored by \
         `opentide validate query`."
    );
    let twice = opentide(
        &ws,
        &["--json", "validate", "--strict", "query", "--strict"],
        &[],
    );
    assert_eq!(twice.code, 2);
    assert!(
        twice.json()["message"]
            .as_str()
            .unwrap()
            .contains("Pass --strict once, before or after `query`, not both")
    );
}

/// Runs git in `dir`, without the host's configuration.
fn git(dir: &Path, args: &[&str]) {
    let status = isolate::command(&mut std::process::Command::new("git"))
        .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
        .args(args)
        .current_dir(dir)
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?}");
}

#[test]
fn a_platform_s_profile_decides_which_tables_a_query_file_may_read() {
    let (_scratch, ws) = corpus();
    // `SecurityEvent` is a Sentinel table, not a Microsoft Defender one.
    std::fs::write(ws.join("c.kql"), "SecurityEvent | take 1\n").unwrap();
    let plain = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "c.kql"],
        &[],
    );
    assert_eq!(plain.code, 0, "{}", plain.stdout);
    assert_eq!(plain.json()["status"], "passed");
    let profiled = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "microsoft_defender",
            "--file",
            "c.kql",
        ],
        &[],
    );
    let document = profiled.json();
    assert_eq!(profiled.code, 1, "{}", profiled.stdout);
    assert_eq!(document["status"], "failed");
    assert_eq!(failure_code(&document), "issues_found");
    let codes: Vec<&str> = document["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["code"].as_str().unwrap())
        .collect();
    assert_eq!(codes, ["kql_unknown_table"], "{document}");
}

/// A near miss of a Sentinel table fails `validate query` (exit 1) under its
/// own code; an unknown name that is no near miss still passes with a warning.
#[test]
fn a_misspelt_sentinel_table_fails_a_query_file() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("c.kql"), "SecurityEvnt | take 1\n").unwrap();
    let run = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "sentinel",
            "--file",
            "c.kql",
        ],
        &[],
    );
    let document = run.json();
    assert_eq!(run.code, 1, "{}", run.stdout);
    assert_eq!(document["status"], "failed");
    assert_eq!(failure_code(&document), "issues_found");
    let codes: Vec<&str> = document["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["code"].as_str().unwrap())
        .collect();
    assert_eq!(codes, ["kql_table_misspelt"], "{document}");
    // The near miss is a replacement name (#1950).
    assert_eq!(
        document["diagnostics"][0]["help"], "did you mean \"SecurityEvent\"?",
        "{document}"
    );
    std::fs::write(ws.join("c.kql"), "VendorFirewallEvents | take 1\n").unwrap();
    let run = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--platform",
            "sentinel",
            "--file",
            "c.kql",
        ],
        &[],
    );
    assert_eq!(run.code, 0, "{}", run.stdout);
}

#[test]
fn error_files_counts_each_file_once() {
    let (_scratch, ws) = corpus();
    let path = ws.join(SENTINEL_RULE);
    let text = std::fs::read_to_string(&path).unwrap();
    let broken = text.replace(
        "      SecurityEvent\n      | where EventID == 4688\n      | take 1\n",
        "      SecurityEvent | where\n",
    );
    assert_ne!(broken, text);
    // A second rejected query in the same file, on another platform.
    let broken =
        format!("{broken}  microsoft_defender:\n    query: |\n      DeviceProcessEvents | where\n");
    std::fs::write(&path, broken).unwrap();
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--file", SENTINEL_RULE],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(document["queries_validated"], 2);
    assert_eq!(document["summary"]["errors"], 2, "{document}");
    assert_eq!(document["summary"]["error_files"], 1, "{document}");
}

#[test]
fn a_placeholder_query_is_neither_checked_nor_counted_by_validate_query() {
    let (_scratch, ws) = corpus();
    let path = ws.join(SENTINEL_RULE);
    let text = std::fs::read_to_string(&path).unwrap();
    let placeholder = text.replace(
        "    query: |\n      SecurityEvent\n      | where EventID == 4688\n      | take 1\n",
        "    query: ...  # opentide:placeholder\n",
    );
    assert_ne!(placeholder, text);
    std::fs::write(&path, placeholder).unwrap();
    std::fs::write(ws.join("a.kql"), "SecurityEvent | take 1\n").unwrap();
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--file",
            SENTINEL_RULE,
            "--file",
            "a.kql",
        ],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    assert_eq!(document["queries_validated"], 1, "{document}");
    assert_eq!(document["queries"][0]["path"], "a.kql");
    assert_eq!(document["diagnostics"], serde_json::json!([]));
}

#[test]
fn a_query_file_is_shown_relative_to_the_workspace_root_or_as_typed() {
    let (scratch, ws) = corpus();
    let sub = ws.join("sub");
    std::fs::create_dir_all(&sub).unwrap();
    std::fs::write(sub.join("a.kql"), "SecurityEvent | take 1\n").unwrap();
    let inside = opentide(
        &sub,
        &["--json", "validate", "query", "--file", "a.kql"],
        &[],
    );
    assert_eq!(inside.code, 0, "{}", inside.stdout);
    assert_eq!(inside.json()["queries"][0]["path"], "sub/a.kql");
    // A file outside the workspace keeps the path it was given.
    let outside = scratch.path().join("outside.kql");
    std::fs::write(&outside, "SecurityEvent | take 1\n").unwrap();
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--file", "../outside.kql"],
        &[],
    );
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    assert_eq!(ran.json()["queries"][0]["path"], "../outside.kql");
}

#[test]
fn changed_refuses_a_query_file() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("q.kql"), "SecurityEvent | take 1\n").unwrap();
    let ran = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "query",
            "--changed",
            "--file",
            "q.kql",
        ],
        &[],
    );
    let document = ran.json();
    assert_eq!(ran.code, 2, "{}", ran.stdout);
    assert_eq!(failure_code(&document), "usage_error");
    assert_eq!(
        document["message"],
        "--changed cannot be combined with --file or --uuid"
    );
}

#[test]
fn changed_in_a_repository_with_no_commit_warns() {
    let (_scratch, ws) = corpus();
    git(&ws, &["init", "-q", "-b", "main"]);
    let ran = opentide(
        &ws,
        &["--json", "validate", "query", "--changed"],
        &[(
            "GIT_CEILING_DIRECTORIES",
            ws.parent().unwrap().to_str().unwrap(),
        )],
    );
    let document = ran.json();
    assert_eq!(ran.code, 0, "{}", ran.stdout);
    assert_eq!(document["scope"], "changed");
    assert_eq!(document["queries_validated"], 0);
    let warnings = document["warnings"].as_array().unwrap();
    assert!(
        warnings.iter().any(|warning| warning
            .as_str()
            .unwrap()
            .ends_with("commit the rules, or drop --changed to check every rule")),
        "{document}"
    );
}

#[test]
fn file_strict_and_queries_typed_before_query_are_handed_down() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join("bad.kql"), "SecurityEvent | where\n").unwrap();
    // --file on `validate`: only the query file is checked.
    let file = opentide(
        &ws,
        &["--json", "validate", "--file", "bad.kql", "query"],
        &[],
    );
    let document = file.json();
    assert_eq!(file.code, 1, "{}", file.stdout);
    assert_eq!(document["queries_validated"], 1);
    assert_eq!(document["queries"][0]["path"], "bad.kql");
    // --queries warn on `validate`: the rejection is a warning.
    let warned = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "--queries",
            "warn",
            "query",
            "--file",
            "bad.kql",
        ],
        &[],
    );
    let document = warned.json();
    assert_eq!(warned.code, 0, "{}", warned.stdout);
    assert_eq!(document["diagnostics"][0]["severity"], "warning");
    // --strict on `validate`: the warning fails the run.
    let strict = opentide(
        &ws,
        &[
            "--json",
            "validate",
            "--strict",
            "query",
            "--file",
            "bad.kql",
            "--queries",
            "warn",
        ],
        &[],
    );
    let document = strict.json();
    assert_eq!(strict.code, 1, "{}", strict.stdout);
    assert_eq!(failure_code(&document), "issues_found");
    // --type is `validate`'s own: refused, not dropped.
    let typed = opentide(&ws, &["--json", "validate", "--type", "rule", "query"], &[]);
    let document = typed.json();
    assert_eq!(typed.code, 2, "{}", typed.stdout);
    assert_eq!(failure_code(&document), "usage_invalid_value");
    assert_eq!(
        document["message"],
        "--type configures `opentide validate` itself and would be ignored by \
         `opentide validate query`."
    );
}

/// A rule with one Carbon Black Cloud block and hunts for several systems.
const HUNTS: &str = "name: Hunts\n\
metadata:\n  uuid: 00000000-0000-4000-8003-0000000004e7\n  schema: rule::1.1\n  version: 1\n  created: 2026-12-23\n  modified: 2026-12-23\n  tlp: clear\n\
description: d\n\
response:\n  procedure:\n    analysis: a\n    searches:\n\
\x20     - purpose: broken\n        system: sentinel\n        query: SecurityEvent | wher EventID == 1\n\
\x20     - purpose: a search, not a correlation rule\n        system: datadog\n        query: '*:mimikatz'\n\
\x20     - purpose: broken\n        system: elastic\n        language: eql\n        query: process where\n\
\x20     - purpose: no language\n        system: elastic\n        query: process where\n\
\x20     - purpose: misspelt\n        system: carbon_black_cloud\n        query: process_nmae:hunt.exe\n\
\x20     - purpose: not a platform\n        system: SIEM\n        query: '((('\n\
configurations:\n  carbon_black_cloud:\n    schema: platform::carbon_black_cloud::1.0\n    status: STAGING\n    query: process_nmae:x\n";
const HUNTS_FILE: &str = "objects/rules/hunts.yaml";

/// `(field path, platform, language, errors)` of each query a run checked.
fn checked(document: &Value) -> Vec<(String, String, String, u64)> {
    document["queries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|query| {
            let path: Vec<&str> = query["field_path"]
                .as_array()
                .unwrap()
                .iter()
                .map(|part| part.as_str().unwrap())
                .collect();
            (
                path.join("."),
                query["platform"].as_str().unwrap().to_owned(),
                query["language"].as_str().unwrap().to_owned(),
                query["errors"].as_u64().unwrap(),
            )
        })
        .collect()
}

/// #4487: a hunt is checked under the search profile of its `system`, and an Elastic one in the
/// `language` it names (#4490); one whose language is unknown is not checked.
#[test]
fn hunts_are_checked_as_searches_of_their_system() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join(HUNTS_FILE), HUNTS).unwrap();
    let hunt = |index: usize, platform: &str, language: &str, errors: u64| {
        (
            format!("response.procedure.searches.{index}.query"),
            platform.to_owned(),
            language.to_owned(),
            errors,
        )
    };
    let words = ["--json", "validate", "query", "--file", HUNTS_FILE];
    let ran = opentide(&ws, &words, &[]);
    let document = ran.json();
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(
        checked(&document),
        [
            hunt(0, "sentinel", "kql", 1),
            // `*:term` is an error in a detection rule's query alone.
            hunt(1, "datadog", "datadog", 0),
            hunt(2, "elastic", "eql", 1),
            hunt(4, "carbon_black_cloud", "lucene", 0),
            (
                "configurations.carbon_black_cloud.query".to_owned(),
                "carbon_black_cloud".to_owned(),
                "lucene".to_owned(),
                0
            ),
        ],
        "{}",
        ran.stdout
    );
    assert_eq!(document["queries_validated"], 5);
    assert_eq!(document["summary"]["errors"], 2);
    // `--platform` selects a hunt by its `system`, as it selects a block.
    for (platform, code, count) in [("sentinel", 1, 1), ("carbon_black_cloud", 0, 2)] {
        let ran = opentide(&ws, &[&words[..], &["--platform", platform]].concat(), &[]);
        let document = ran.json();
        assert_eq!(ran.code, code, "{}", ran.stdout);
        assert_eq!(document["queries_validated"], count, "{}", ran.stdout);
        assert_eq!(document["platforms"], serde_json::json!([platform]));
    }
    // `validate` counts and rejects the same queries.
    let ran = opentide(&ws, &["--json", "validate", "--file", HUNTS_FILE], &[]);
    assert_eq!(ran.json()["summary"]["queries"], 5, "{}", ran.stdout);
}

/// #4486: a near miss of a Carbon Black Cloud field is lint's warning, in a block and in a hunt.
#[test]
fn lint_reports_a_misspelt_carbon_black_field() {
    let (_scratch, ws) = corpus();
    std::fs::write(ws.join(HUNTS_FILE), HUNTS).unwrap();
    let ran = opentide(&ws, &["--json", "lint", "--file", HUNTS_FILE], &[]);
    let document = ran.json();
    let found: Vec<(&str, u64, &str)> = document["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|item| item["code"] == "cbc_unknown_field")
        .map(|item| {
            (
                item["severity"].as_str().unwrap(),
                item["line"].as_u64().unwrap(),
                item["help"].as_str().unwrap(),
            )
        })
        .collect();
    let help = "did you mean \"process_name\"?";
    assert_eq!(
        found,
        [("warning", 29, help), ("warning", 37, help)],
        "{}",
        ran.stdout
    );
}
