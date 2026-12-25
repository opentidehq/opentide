//! `opentide explain query` (#4524): what a query or a rule does, as text and as
//! its module of the detection MIR, and what the command refuses. Each runs
//! in-process on a copy of the tide corpus (`common/replay.rs`).

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken fixture is a failure"
)]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/replay.rs"]
mod replay;
use cli::{Cli, Ran};

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

const SENTINEL_UUID: &str = "00000000-0000-4000-8003-000000000001";

/// A copy of the tide corpus; the directory that holds it and the workspace.
fn corpus() -> (tempfile::TempDir, PathBuf) {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    replay::fixture("tide-corpus", &ws);
    (scratch, ws)
}

/// Runs `opentide explain query <words>`.
fn explain(cwd: &Path, words: &[&str]) -> Ran {
    let words: Vec<&str> = ["explain", "query"].iter().chain(words).copied().collect();
    Cli::at(cwd).home().run(&words)
}

/// The document of `opentide --json explain query <words>`.
fn document(cwd: &Path, words: &[&str]) -> (Value, i32) {
    let words: Vec<&str> = ["--json", "explain", "query"]
        .iter()
        .chain(words)
        .copied()
        .collect();
    let ran = Cli::at(cwd).home().run(&words);
    (ran.json(), ran.code)
}

/// A file of the workspace.
fn write(ws: &Path, name: &str, text: &str) {
    let path = ws.join(name);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

#[test]
fn a_query_is_explained_as_text() {
    let (_scratch, ws) = corpus();
    let ran = explain(
        &ws,
        &[
            "--platform",
            "sentinel",
            "SigninLogs | summarize n=count() by UserPrincipalName | where n > 5",
        ],
    );
    assert_eq!(ran.code, 0, "{}", ran.stderr);
    for line in [
        "sentinel · kql",
        "rows of SigninLogs",
        "group by UserPrincipalName",
        "n > 5",
    ] {
        assert!(ran.stdout.contains(line), "{line}: {}", ran.stdout);
    }
}

#[test]
fn the_document_has_the_module_and_places_in_characters() {
    let (_scratch, ws) = corpus();
    // The é is two bytes and one column.
    let query = "SigninLogs\n| where 'é' != '' and rand() > 0.5";
    let (document, code) = document(&ws, &["--platform", "sentinel", query]);
    assert_eq!(code, 0, "{document}");
    let one = &document["queries"][0];
    assert_eq!(one["language"], "kql");
    assert_eq!(one["query"], query);
    assert_eq!(one["module"]["mir"], "1.0");
    assert_eq!(one["reason"], Value::Null);
    assert_eq!(document["rule"], Value::Null);
    let rand = &one["not_computed"][0];
    assert_eq!(rand["name"], "rand", "{one}");
    assert_eq!(rand["conversion"], false, "{one}");
    assert_eq!(
        [
            &rand["line"],
            &rand["column"],
            &rand["end_line"],
            &rand["end_column"]
        ],
        [&json!(2), &json!(23), &json!(2), &json!(29)],
        "{one}"
    );
}

#[test]
fn a_rule_has_its_alert_level() {
    let (_scratch, ws) = corpus();
    for words in [
        ["--rule", SENTINEL_UUID],
        ["--file", "objects/rules/rule-0001-sentinel-kql.yaml"],
    ] {
        let (document, code) = document(&ws, &words);
        assert_eq!(code, 0, "{document}");
        assert_eq!(document["rule"]["uuid"], SENTINEL_UUID);
        let one = &document["queries"][0];
        assert_eq!(
            one["module"]["alert"]["schedule"]["lookback"]["value"], "2h",
            "{one}"
        );
        assert_eq!(one["missing"], json!([]), "{one}");
        // The five minutes that Sentinel waits are nowhere in the rule.
        assert_eq!(one["limits"][0]["from"], "engine", "{one}");
    }
}

#[test]
fn a_query_comes_from_a_file_or_from_stdin() {
    let (_scratch, ws) = corpus();
    write(&ws, "hunt.cql", "#event_simpleName=ProcessRollup2\n");
    let (from_file, code) = document(&ws, &["--query-file", "hunt.cql"]);
    assert_eq!(code, 0, "{from_file}");
    assert_eq!(from_file["queries"][0]["language"], "cql");
    let (missing, code) = document(&ws, &["--query-file", "none.cql"]);
    assert_eq!(code, 2, "{missing}");
}

#[test]
fn what_it_cannot_explain_is_refused_with_the_reason() {
    let (_scratch, ws) = corpus();
    for (words, code, says) in [
        (&[][..], 2, "nothing to explain"),
        (&["index=main"], 2, "which language"),
        (&["--platform", "sentinel", " "], 2, "the query is empty"),
        (
            &["--platform", "sentinel", "--language", "spl", "index=main"],
            2,
            "not spl",
        ),
        (
            &["--platform", "sentinel", "--tenant", "x", "SigninLogs"],
            2,
            "--tenant is for --rule and --file",
        ),
        (
            &["--rule", SENTINEL_UUID, "--language", "kql"],
            2,
            "a rule's block says its own",
        ),
        (
            &["--rule", SENTINEL_UUID, "--platform", "splunk"],
            2,
            "has no splunk configuration",
        ),
        (
            &["--rule", SENTINEL_UUID, "--tenant", "nowhere"],
            2,
            "no tenant named",
        ),
        (
            &["--rule", SENTINEL_UUID, "SigninLogs"],
            2,
            "cannot be combined",
        ),
        (
            &["--platform", "sentinel", "SigninLogs | where"],
            1,
            "does not parse",
        ),
        (
            &["--platform", "bitdefender", "rule a"],
            1,
            "no module for yara",
        ),
    ] {
        let (document, ended) = document(&ws, words);
        assert_eq!(ended, code, "{words:?}: {document}");
        let message = document["message"].as_str().unwrap();
        assert!(message.contains(says), "{words:?}: {message}");
        assert_eq!(document["ok"], false, "{words:?}");
    }
}

/// HarfangLab's block is explained as the Sigma document that a deploy writes.
#[test]
fn a_harfanglab_rule_is_explained_as_its_sigma() {
    let (_scratch, ws) = corpus();
    let rule = "objects/rules/rule-0007-harfanglab-deploy-only.yaml";
    let (document, ended) = document(&ws, &["--file", rule]);
    assert_eq!(ended, 0, "{document}");
    let one = &document["queries"][0];
    assert_eq!(one["language"], "sigma");
    assert!(
        one["query"]
            .as_str()
            .unwrap()
            .contains("condition: selection"),
        "{one}"
    );
    assert!(one["module"].to_string().contains("cmd.exe"), "{one}");
    assert_eq!(one["module"]["alert"]["unit"], "event", "{one}");

    // An exclusion is named in the module, and the query is the author's.
    let path = ws.join(rule);
    let written = std::fs::read_to_string(&path).unwrap();
    let entry = "    exclusions:\n      - {name: lab, reason: r, owner: o, \
                 match: [{field: User, is: x}]}\n    sigma:\n";
    std::fs::write(&path, written.replace("    sigma:\n", entry)).unwrap();
    let (document, ended) = self::document(&ws, &["--file", rule]);
    assert_eq!(ended, 0, "{document}");
    let excluded = &document["queries"][0];
    assert_eq!(excluded["query"], one["query"], "{excluded}");
    let module = excluded["module"].to_string();
    assert!(module.contains("exclusion::lab"), "{excluded}");
}

/// The definition of a macro on the one tenant the rule deploys to.
#[test]
fn a_splunk_macro_is_read_from_the_workspace() {
    let (_scratch, ws) = corpus();
    let config = std::fs::read_to_string(ws.join(".opentide/configurations/platforms/splunk.toml"));
    let mut text = config.unwrap_or_default();
    if !text.contains("[[tenants]]") {
        text.push_str(
            "\n[[tenants]]\nname = \"one\"\n[tenants.setup]\nurl = \"https://splunk.example\"\napp = \"search\"\n",
        );
    }
    text.push_str(
        "\n[[macros]]\nname = \"admins\"\ndefinition = \"user=root\"\ntenants = [\"one\"]\n",
    );
    write(&ws, ".opentide/configurations/platforms/splunk.toml", &text);
    let rule = ws.join("objects/rules/rule-0003-splunk-spl.yaml");
    let written = std::fs::read_to_string(&rule).unwrap();
    std::fs::write(&rule, written.replace("index=main", "index=main `admins`")).unwrap();
    let (document, code) = document(&ws, &["--file", "objects/rules/rule-0003-splunk-spl.yaml"]);
    assert_eq!(code, 0, "{document}");
    let one = &document["queries"][0];
    assert!(one["query"].as_str().unwrap().contains("`admins`"), "{one}");
    assert_eq!(one["not_computed"], json!([]), "{one}");
    assert!(one["module"].to_string().contains("\"root\""), "{one}");
}

/// A rule is explained with the exclusions that its deploy to the tenant writes,
/// its own and those of `exclusions.toml`; one that does not apply is not there.
#[test]
fn a_rule_has_the_exclusions_of_its_tenant() {
    let (_scratch, ws) = corpus();
    write(
        &ws,
        ".opentide/configurations/platforms/sentinel.toml",
        "[[tenants]]\nname = \"lab\"\n[[tenants]]\nname = \"soc\"\n",
    );
    let file = "objects/rules/rule-0001-sentinel-kql.yaml";
    let rule = std::fs::read_to_string(ws.join(file)).unwrap();
    let entry = |name: &str, more: &str| {
        format!(
            "      - name: {name}\n        reason: r\n        owner: o\n{more}        match:\n          - field: Account\n            is: {name}-host\n"
        )
    };
    let exclusions = [
        entry("every", ""),
        entry(
            "ours",
            "        expires: 2999-01-01\n        tenants: [lab]\n",
        ),
        entry("past", "        expires: 2020-01-01\n"),
    ]
    .concat();
    write(
        &ws,
        file,
        &rule.replace(
            "    scheduling:\n",
            &format!("    exclusions:\n{exclusions}    scheduling:\n"),
        ),
    );
    let told = |tenant: &[&str]| {
        let words = [&["--file", file], tenant].concat();
        let (document, code) = document(&ws, &words);
        assert_eq!(code, 0, "{document}");
        let one = &document["queries"][0];
        let module = one["module"].to_string();
        let has: Vec<&str> = ["every", "ours", "past"]
            .into_iter()
            .filter(|name| module.contains(&format!("{name}-host")))
            .collect();
        (has, one["missing"].clone())
    };
    assert_eq!(
        told(&["--tenant", "lab"]),
        (vec!["every", "ours"], json!([]))
    );
    assert_eq!(told(&["--tenant", "soc"]), (vec!["every"], json!([])));
    assert_eq!(
        told(&[]),
        (
            vec!["every"],
            json!(["the exclusions of some tenants: pass --tenant"])
        )
    );
    // Each is by its name, and the query as its author wrote it.
    write(
        &ws,
        ".opentide/configurations/exclusions.toml",
        "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2999-01-01\n[[exclusions.match.sentinel]]\nfield = \"Account\"\nis = \"scanner-host\"\n[exclusions.conditions]\nrules = [\"00000000-0000-4000-8003-000000000001\"]\n",
    );
    let (found, code) = document(&ws, &["--file", file, "--tenant", "lab"]);
    assert_eq!(code, 0, "{found}");
    let one = &found["queries"][0];
    let entry = |name: &str, from: &str| json!({ "name": name, "from": from, "left_out": [] });
    assert_eq!(
        one["exclusions"],
        json!([
            entry("every", "rule"),
            entry("ours", "rule"),
            entry("scanner", "workspace")
        ])
    );
    let (query, sent) = (
        one["query"].as_str().unwrap(),
        one["sent"].as_str().unwrap(),
    );
    assert!(!query.contains("-host"), "{query}");
    assert!(sent.contains("scanner-host"), "{sent}");
    let ran = explain(&ws, &["--file", file, "--tenant", "lab"]);
    let line = "where, by the exclusions every, ours, scanner";
    assert!(ran.stdout.contains(line), "{}", ran.stdout);
    // A file with an error excludes nobody knows what: nothing is explained without it.
    write(
        &ws,
        ".opentide/configurations/exclusions.toml",
        "[[exclusions]]\nname = 1\n",
    );
    let (document, code) = document(&ws, &["--file", file, "--tenant", "lab"]);
    assert_eq!(code, 1, "{document}");
}

/// A YARA-L rule is one text that deploy puts together: its places are in the rule
/// without the exclusions.
#[test]
fn a_yaral_rule_has_its_exclusions_by_name() {
    let (_scratch, ws) = corpus();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml");
    let rule = std::fs::read_to_string(fixture).unwrap().replace(
        "    run_frequency: LIVE\n",
        "    run_frequency: LIVE\n    exclusions:\n      - name: lab\n        reason: r\n        owner: o\n        match: [{field: $e.principal.hostname, is: build-01}]\n",
    );
    write(&ws, "objects/rules/yaral.yaml", &rule);
    let (found, code) = document(&ws, &["--file", "objects/rules/yaral.yaml"]);
    assert_eq!(code, 0, "{found}");
    let one = &found["queries"][0];
    let line = "    not ($e.principal.hostname = \"build-01\" nocase)\n";
    let sent = one["sent"].as_str().unwrap();
    assert!(sent.contains(line), "{sent}");
    assert_eq!(one["query"], sent.replace(line, ""));
    assert_eq!(one["exclusions"][0]["name"], "lab");
    let module = one["module"].to_string();
    assert!(module.contains("exclusion::lab"), "{module}");
}

/// A CrowdStrike rule's exclusions, and a SentinelOne rule's in each query of its
/// correlation.
#[test]
fn a_falcon_and_a_sentinel_one_rule_have_their_exclusions_by_name() {
    let (_scratch, ws) = corpus();
    for (rule, platform, field, queries) in [
        ("crowdstrike-minimal", "crowdstrike", "ComputerName", 1),
        ("s1-single", "sentinel_one", "endpoint.name", 1),
        ("s1-correlation", "sentinel_one", "endpoint.name", 2),
    ] {
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
            "../../tests/golden/payloads/corpus/objects/rules/{rule}.yaml"
        ));
        let block = format!("  {platform}:\n");
        let text = std::fs::read_to_string(fixture).unwrap().replace(
            &block,
            &format!(
                "{block}    exclusions:\n      - name: lab\n        reason: r\n        owner: o\n        \
                 match: [{{field: {field}, is: lab-01}}]\n"
            ),
        );
        write(&ws, "objects/rules/one.yaml", &text);
        let (found, code) = document(&ws, &["--file", "objects/rules/one.yaml"]);
        assert_eq!(code, 0, "{rule}: {found}");
        let all = found["queries"].as_array().unwrap();
        assert_eq!(all.len(), queries, "{rule}");
        for one in all {
            let sent = one["sent"].as_str().unwrap();
            assert!(sent.contains("lab-01"), "{rule}: {sent}");
            assert!(!one["query"].to_string().contains("lab-01"), "{one}");
            assert_eq!(
                one["exclusions"],
                json!([{ "name": "lab", "from": "rule", "left_out": [] }])
            );
            let module = one["module"].to_string();
            assert!(module.contains("exclusion::lab"), "{module}");
            let said = one["missing"].to_string();
            assert!(!said.contains("exclusions"), "{said}");
        }
    }
}

/// A Sysdig rule's exclusions are exceptions that deploy sends beside its condition: the
/// module has them, and `query` is all of the condition.
#[test]
fn a_sysdig_rule_has_its_exclusions_by_name() {
    let (_scratch, ws) = corpus();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/golden/fixtures/deploy-tenants/objects/rules/sysdig-a-create.yaml");
    let rule = std::fs::read_to_string(fixture).unwrap().replace(
        "  sysdig:\n",
        "  sysdig:\n    exclusions:\n      - name: lab\n        reason: r\n        owner: o\n        match: [{field: container.name, is: build-01}]\n",
    );
    write(&ws, "objects/rules/sysdig.yaml", &rule);
    let (found, code) = document(&ws, &["--file", "objects/rules/sysdig.yaml"]);
    assert_eq!(code, 0, "{found}");
    let one = &found["queries"][0];
    assert_eq!(one["sent"], Value::Null, "{one}");
    assert_eq!(
        one["exclusions"],
        json!([{ "name": "lab", "from": "rule", "left_out": [] }])
    );
    let main = &one["module"]["plans"]["main"];
    assert_eq!(main["from"], "rule", "{main}");
    assert_eq!(main["via"][0]["name"], "exclusion::lab", "{main}");
}

/// The options that name a query do not take the code of `opentide explain <code>`.
#[test]
fn a_code_is_still_explained() {
    let (_scratch, ws) = corpus();
    let ran = Cli::at(&ws).home().run(&["explain", "vocab_unknown"]);
    assert_eq!(ran.code, 0, "{}", ran.stderr);
    assert!(ran.stdout.contains("vocab_unknown"), "{}", ran.stdout);
}

/// An Elastic rule is explained with what the block says beside its query, and
/// what the module cannot say of it is named.
#[test]
fn an_elastic_rule_is_explained_with_its_block() {
    let (_scratch, ws) = corpus();
    let rule = "objects/rules/rule-0009-elastic-kql.yaml";
    let written = std::fs::read_to_string(ws.join(rule)).unwrap();
    let (head, _) = written.split_once("  elastic:\n").unwrap();
    let common = "    enabled: true\n    schema: platform::elastic::1.0\n    status: STAGING\n    \
                  name: a\n";
    for (block, language, module, missing) in [
        (
            "    type: query\n    index: [logs-a, logs-b]\n    query: 'process.name: cmd.exe'\n",
            "kuery",
            &["logs-a", "logs-b", "cmd.exe"][..],
            &[][..],
        ),
        (
            "    type: query\n    language: lucene\n    query: 'process.name:cmd.exe'\n    \
             index: [logs-a]\n    filters:\n      - {field: host.name, value: x, negate: true}\n",
            "lucene",
            &["cmd.exe"],
            &["the rule's filters are not applied"],
        ),
        (
            "    type: esql\n    query: 'FROM logs-* | WHERE a == 1'\n",
            "esql",
            &["logs-*", "101"],
            &[],
        ),
        (
            "    type: esql\n    query: 'FROM logs-* | WHERE a == 1'\n    scheduling: {interval: 5m, \
             lookback: 1m, max_alerts: 7}\n",
            "esql",
            &["\"value\":8"],
            &[],
        ),
        (
            "    type: eql\n    index: [logs-a]\n    query: 'process where process.name == \
             \"cmd.exe\"'\n    eql: {event_category_override: kind}\n    exceptions: {endpoint: \
             true}\n",
            "eql",
            &["cmd.exe", "\"kind\""],
            &["its exception lists"],
        ),
        (
            "    type: threshold\n    index: [logs-a]\n    query: 'process.name: a'\n    \
             threshold: {field: [host.name], value: 5}\n",
            "kuery",
            &["\"trigger\"", "logs-a"],
            &["runs overlap"],
        ),
    ] {
        write(&ws, rule, &format!("{head}  elastic:\n{common}{block}"));
        let (document, code) = document(&ws, &["--file", rule]);
        assert_eq!(code, 0, "{block}: {document}");
        let one = &document["queries"][0];
        assert_eq!(one["language"], language, "{one}");
        let whole = one["module"].to_string();
        for part in module {
            assert!(whole.contains(part), "{part}: {whole}");
        }
        let said = one["missing"].to_string().replace("\\\"", "\"");
        for part in missing {
            assert!(said.contains(part), "{part}: {said}");
        }
        assert!(
            !said.contains("indices") && !said.contains("logic is not applied"),
            "{block}: {said}"
        );
    }
}

/// The exclusions of an Elastic rule are one of its `filters`: the module has them, and
/// what it lacks are the filters the rule writes itself.
#[test]
fn an_elastic_rule_has_its_exclusions_by_name() {
    let (_scratch, ws) = corpus();
    let rule = "objects/rules/rule-0009-elastic-kql.yaml";
    let written = std::fs::read_to_string(ws.join(rule)).unwrap();
    let (head, _) = written.split_once("  elastic:\n").unwrap();
    let common = "    enabled: true\n    schema: platform::elastic::1.0\n    status: STAGING\n    \
                  name: a\n    index: [logs-*]\n    exclusions:\n      - name: lab\n        \
                  reason: r\n        owner: o\n        match: [{field: host.name, is: lab-01}]\n";
    let filters = "    filters:\n      - {field: host.name, value: x, negate: true}\n";
    for (block, sources) in [
        ("    type: query\n    query: 'process.name: a'\n", 1),
        (
            "    type: eql\n    query: 'sequence by host.id [process where true] \
             [network where true]'\n",
            2,
        ),
    ] {
        for (filters, missing) in [("", false), (filters, true)] {
            write(
                &ws,
                rule,
                &format!("{head}  elastic:\n{common}{block}{filters}"),
            );
            let (document, code) = document(&ws, &["--file", rule]);
            assert_eq!(code, 0, "{block}: {document}");
            let one = &document["queries"][0];
            assert_eq!(one["sent"], Value::Null, "{one}");
            assert_eq!(
                one["exclusions"],
                json!([{ "name": "lab", "from": "rule", "left_out": [] }])
            );
            let module = one["module"].to_string();
            // Each source has the filter and its one test.
            assert_eq!(
                module.matches("exclusion::lab").count(),
                2 * sources,
                "{module}"
            );
            let said = one["missing"].to_string();
            assert!(!said.contains("exclusions"), "{said}");
            let filters = said.contains("the rule's filters are not applied");
            assert_eq!(filters, missing, "{said}");
        }
    }
}

/// Lucene is read as its platform reads it.
#[test]
fn a_lucene_query_is_read_in_the_dialect_of_its_platform() {
    let (_scratch, ws) = corpus();
    for (platform, query) in [
        ("graylog", "source:a AND level:3"),
        ("carbon_black_cloud", "process_name:cmd.exe"),
    ] {
        let (document, code) = document(&ws, &["--platform", platform, query]);
        assert_eq!(code, 0, "{platform}: {document}");
        assert_eq!(document["queries"][0]["language"], "lucene", "{platform}");
    }
}

/// Indices that the rule does not name are said, and not taken as known.
#[test]
fn indices_that_a_rule_does_not_name_are_said() {
    let (_scratch, ws) = corpus();
    let rule = "objects/rules/rule-0009-elastic-kql.yaml";
    let written = std::fs::read_to_string(ws.join(rule)).unwrap();
    let own = "    index:\n      - logs-*\n";
    assert!(written.contains(own));
    for (instead, says) in [
        ("", "pass --tenant"),
        ("    data_view_id: security\n", "data view"),
    ] {
        write(&ws, rule, &written.replace(own, instead));
        let (document, code) = document(&ws, &["--file", rule]);
        assert_eq!(code, 0, "{document}");
        let said = document["queries"][0]["missing"].to_string();
        assert!(said.contains("indices") && said.contains(says), "{said}");
    }
}
