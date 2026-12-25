//! A rule's exclusions in the editor (exclusions 1.0, "The language server"),
//! over stdio: each query the rule is deployed as is checked, a fault lands
//! on the exclusion that causes it, `exclusions.toml` is checked against the
//! rules it reaches, and `opentide/compiledExclusions` shows each query.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Lsp, Scratch, file_uri, published_for};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

const UUID: &str = "00000000-0000-4000-8003-000000000010";

const TENANTS: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"alpha\"\n\n\
                       [[tenants]]\nname = \"beta\"\n\n[[tenants]]\nname = \"gamma\"\n";

/// A Sentinel rule whose block is `query` and `exclusions`.
fn rule(query: &str, exclusions: &str) -> String {
    format!(
        "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
         sentinel:\n    status: PRODUCTION\n    query: {query}\n{exclusions}"
    )
}

/// An entry of a rule, scoped to `tenant`, whose filter is the `raw` or
/// `match` line.
fn entry(name: &str, tenant: &str, filter: &str) -> String {
    format!(
        "      - name: {name}\n        reason: r\n        owner: o\n        \
         tenants: [{tenant}]\n        expires: 2999-01-01\n        {filter}\n"
    )
}

/// An `exclusions.toml` with one entry, `name`, targeting `uuid`.
fn file(name: &str, uuid: &str) -> String {
    format!(
        "[[exclusions]]\nname = \"{name}\"\nreason = \"r\"\nowner = \"o\"\n\
         expires = 2999-01-01\n[exclusions.conditions]\nrules = [\"{uuid}\"]\n\
         [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"a\"\n"
    )
}

struct Fixture {
    _scratch: Scratch,
    root: PathBuf,
}

impl Fixture {
    fn new(name: &str, rule: &str) -> Self {
        let scratch = Scratch::new(&format!("compiled-exclusions-{name}"));
        let root = scratch.0.clone();
        let platforms = root.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(platforms.join("sentinel.toml"), TENANTS).unwrap();
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::write(root.join("objects/rules/a.yaml"), rule).unwrap();
        Self {
            _scratch: scratch,
            root,
        }
    }

    fn rule(&self) -> PathBuf {
        self.root.join("objects/rules/a.yaml")
    }

    fn exclusions(&self) -> PathBuf {
        self.root.join(".opentide/configurations/exclusions.toml")
    }

    fn start(&self) -> Lsp {
        let mut lsp = Lsp::spawn();
        lsp.request(
            "initialize",
            json!({
                "capabilities": {
                    "textDocument": { "publishDiagnostics": {
                        "relatedInformation": true,
                        "tagSupport": { "valueSet": [1, 2] },
                    } },
                    "workspace": { "didChangeWatchedFiles": { "dynamicRegistration": true } },
                },
                "rootUri": file_uri(&self.root),
            }),
        );
        lsp.notify("initialized", json!({}));
        lsp
    }
}

fn open(lsp: &mut Lsp, path: &Path, language: &str, text: &str) -> Vec<Value> {
    let uri = file_uri(path);
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": language, "version": 1, "text": text } }),
    );
    published_for(lsp, &uri)
}

fn exclusion(published: &[Value]) -> Vec<&Value> {
    published
        .iter()
        .filter(|d| {
            d["code"]
                .as_str()
                .is_some_and(|code| code.starts_with("exclusion_"))
                && d["code"] != "exclusion_lifetime"
        })
        .collect()
}

fn line_of(text: &str, needle: &str) -> u64 {
    text.lines().position(|line| line.contains(needle)).unwrap() as u64
}

#[test]
fn a_fault_an_exclusion_introduces_is_on_that_exclusion() {
    let entries = format!(
        "    exclusions:\n{}{}",
        entry("fine", "alpha", "raw: '| where A'"),
        entry("broken", "beta, gamma", "raw: '| where ('"),
    );
    let text = rule("SecurityEvent", &entries);
    let fixture = Fixture::new("fault", &text);
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let found = exclusion(&published);
    assert_eq!(found.len(), 1, "{published:?}");
    assert_eq!(found[0]["code"], "exclusion_query");
    assert_eq!(
        found[0]["range"]["start"]["line"],
        line_of(&text, "where (")
    );
    let message = found[0]["message"].as_str().unwrap();
    assert!(message.contains("exclusion `broken`"), "{message}");
    assert!(message.ends_with("(tenant beta, gamma)"), "{message}");
}

#[test]
fn an_expired_exclusion_is_greyed_and_not_compiled() {
    let entries = format!(
        "    exclusions:\n{}",
        entry("old", "alpha", "raw: '| where ('").replace("2999-01-01", "2000-01-01"),
    );
    let text = rule("SecurityEvent", &entries);
    let fixture = Fixture::new("expired", &text);
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let found = exclusion(&published);
    assert_eq!(found.len(), 1, "{published:?}");
    assert_eq!(found[0]["code"], "exclusion_expired");
    // `DiagnosticTag.Unnecessary`.
    assert_eq!(found[0]["tags"], json!([1]), "{published:?}");
}

/// A host's `visibility.toml` declares the columns where the workspace's
/// configuration declares none: they are not unknown.
#[test]
fn a_column_the_host_s_visibility_declares_does_not_warn() {
    let entries = format!(
        "    exclusions:\n{}",
        entry("own", "alpha", "match: [{field: Contoso_Column, is: b}]"),
    );
    let text = rule("SecurityEvent", &entries);
    let visibility = "[[logsources]]\nname = \"SecurityEvent\"\ndescription = \"d\"\n\
                      system = \"sentinel\"\n[logsources.columns]\n\
                      Contoso_Column = { type = \"string\" }\n";
    for (options, warned) in [
        (Value::Null, 1),
        (json!({ "workspace": { "visibility": visibility } }), 0),
    ] {
        let fixture = Fixture::new("declared", &text);
        let mut lsp = Lsp::spawn();
        lsp.request(
            "initialize",
            json!({
                "capabilities": {},
                "rootUri": file_uri(&fixture.root),
                "initializationOptions": options,
            }),
        );
        lsp.notify("initialized", json!({}));
        let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
        let found = exclusion(&published);
        assert_eq!(found.len(), warned, "{published:?}");
        assert!(
            found.iter().all(|d| d["code"] == "exclusion_field_unknown"),
            "{published:?}"
        );
    }
}

#[test]
fn a_watched_change_of_exclusions_toml_checks_the_open_rule_again() {
    // The query's `;` ends the statement, so any filter after it is at fault.
    let text = rule("'SecurityEvent;'", "");
    let fixture = Fixture::new("watched", &text);
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    assert!(exclusion(&published).is_empty(), "{published:?}");
    std::fs::write(fixture.exclusions(), file("scanner", UUID)).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&fixture.exclusions()), "type": 1 }] }),
    );
    let published = published_for(&mut lsp, &file_uri(&fixture.rule()));
    let found = exclusion(&published);
    assert_eq!(found.len(), 1, "{published:?}");
    assert_eq!(found[0]["code"], "exclusion_query");
    // A workspace exclusion's fault is on the block's query, linked to the
    // entry.
    assert_eq!(found[0]["range"]["start"]["line"], line_of(&text, "query:"));
    let related = &found[0]["relatedInformation"][0];
    assert_eq!(
        related["location"]["uri"],
        file_uri(&fixture.exclusions().canonicalize().unwrap()),
        "{published:?}"
    );
    assert_eq!(
        related["location"]["range"]["start"]["line"],
        line_of(&file("scanner", UUID), "match.sentinel")
    );
}

#[test]
fn an_open_exclusions_toml_is_checked_against_the_rules_it_reaches() {
    let text = rule("'SecurityEvent;'", "");
    let fixture = Fixture::new("file", &text);
    let toml = format!(
        "{}\n{}",
        file("scanner", UUID),
        file("nobody", "00000000-0000-4000-8003-0000000000ff")
    );
    std::fs::write(fixture.exclusions(), &toml).unwrap();
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.exclusions(), "toml", &toml);
    let found = exclusion(&published);
    let codes: Vec<&str> = found.iter().filter_map(|d| d["code"].as_str()).collect();
    assert_eq!(
        codes,
        ["exclusion_unused", "exclusion_query"],
        "{published:?}"
    );
    assert_eq!(
        found[1]["range"]["start"]["line"],
        line_of(&toml, "match.sentinel")
    );
    assert!(
        found[1]["message"]
            .as_str()
            .unwrap()
            .contains(&format!("in rule A ({UUID}) (tenant alpha, beta, gamma)"))
            || found[1]["message"]
                .as_str()
                .unwrap()
                .contains("(tenant alpha, beta, gamma), in rule A"),
        "{published:?}"
    );
    let related = &found[1]["relatedInformation"][0]["location"];
    assert_eq!(
        related["uri"],
        file_uri(&fixture.rule().canonicalize().unwrap())
    );
    assert_eq!(related["range"]["start"]["line"], line_of(&text, "query:"));

    let lenses = lsp.request(
        "textDocument/codeLens",
        json!({ "textDocument": { "uri": file_uri(&fixture.exclusions()) } }),
    );
    let titles: Vec<&str> = lenses["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|lens| lens["command"]["title"].as_str())
        .collect();
    assert_eq!(titles, ["reaches 1 rule, 3 tenants", "reaches no rule"]);

    // A rule edited to leave the file's reach is checked against it again.
    // Opened with the fix, not saved: the buffer is what is read. The file's
    // findings are published ahead of the rule's.
    let fixed = rule("SecurityEvent", "");
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": {
            "uri": file_uri(&fixture.rule()),
            "languageId": "opentide-yaml",
            "version": 1,
            "text": fixed,
        } }),
    );
    let published = published_for(&mut lsp, &file_uri(&fixture.exclusions()));
    let codes: Vec<&str> = exclusion(&published)
        .iter()
        .filter_map(|d| d["code"].as_str())
        .collect();
    assert_eq!(codes, ["exclusion_unused"], "{published:?}");
}

#[test]
fn each_distinct_set_of_exclusions_is_one_variant() {
    let entries = format!(
        "    exclusions:\n{}",
        entry(
            "scanner",
            "beta, gamma",
            "match: [{field: Computer, is: a}]"
        ),
    );
    let text = rule("SecurityEvent", &entries);
    let fixture = Fixture::new("variants", &text);
    let mut lsp = fixture.start();
    open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let uri = file_uri(&fixture.rule());
    let answer = lsp.request(
        "opentide/compiledExclusions",
        json!({ "uri": uri, "platform": "sentinel" }),
    );
    let compiled = "SecurityEvent\n| where not((Computer =~ \"a\"))";
    let scanner = json!({
        "name": "scanner",
        "source": "rule",
        "status": "applied",
        "expires": "2999-01-01",
    });
    assert_eq!(
        answer["result"],
        json!({ "variants": [
            { "tenants": ["alpha"], "exclusions": [], "compiled": "SecurityEvent" },
            { "tenants": ["beta", "gamma"], "exclusions": [scanner], "compiled": compiled },
        ] })
    );
    let one = lsp.request(
        "opentide/compiledExclusions",
        json!({ "uri": uri, "platform": "sentinel", "tenant": "gamma" }),
    );
    assert_eq!(one["result"]["variants"].as_array().unwrap().len(), 1);
    assert_eq!(one["result"]["variants"][0]["compiled"], compiled);
    let kql = lsp.request(
        "opentide/compiledKql",
        json!({ "uri": uri, "query": "Heartbeat", "tenant": "beta" }),
    );
    assert_eq!(
        kql["result"]["compiled"],
        "Heartbeat\n| where not((Computer =~ \"a\"))"
    );
    let splunk = lsp.request(
        "opentide/compiledExclusions",
        json!({ "uri": uri, "platform": "splunk" }),
    );
    assert_eq!(splunk["result"], json!({ "variants": [] }));

    let lenses = lsp.request(
        "textDocument/codeLens",
        json!({ "textDocument": { "uri": uri } }),
    );
    let lens = lenses["result"]
        .as_array()
        .unwrap()
        .iter()
        .find(|lens| lens["command"]["command"] == "opentide.showCompiledExclusions")
        .expect("a lens over the query");
    assert_eq!(lens["command"]["title"], "1 exclusion · 2 variants");
    assert_eq!(lens["command"]["arguments"], json!([uri, "sentinel"]));
    assert_eq!(lens["range"]["start"]["line"], line_of(&text, "query:"));
}

/// `validate`'s own check of a `raw` that is no filter is the editor's too.
#[test]
fn a_raw_that_is_no_filter_is_reported_as_validate_does() {
    let entries = format!(
        "    exclusions:\n{}",
        entry("counting", "alpha", "raw: '| summarize count()'"),
    );
    let text = rule("SecurityEvent", &entries);
    let fixture = Fixture::new("not-a-filter", &text);
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let found = exclusion(&published);
    assert_eq!(found.len(), 1, "{published:?}");
    assert_eq!(found[0]["code"], "exclusion_not_a_filter");
    assert_eq!(
        found[0]["range"]["start"]["line"],
        line_of(&text, "summarize")
    );
}

/// Splunk's variants: its compiled search, the SPL check on it, and no query
/// where an entry cannot be written.
#[test]
fn splunk_shows_its_search_and_refuses_on_the_condition() {
    let entries = format!(
        "    exclusions:\n{}{}",
        entry("fine", "alpha", "match: [{field: dest, is: a}]"),
        entry("broken", "beta", "match: [{field: dest, contains: 'x*'}]"),
    );
    let text = format!(
        "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
         splunk:\n    status: PRODUCTION\n    query: index=main\n{entries}"
    );
    let fixture = Fixture::new("splunk", &text);
    std::fs::write(
        fixture
            .root
            .join(".opentide/configurations/platforms/splunk.toml"),
        TENANTS,
    )
    .unwrap();
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let found = exclusion(&published);
    assert_eq!(found.len(), 1, "{published:?}");
    assert_eq!(found[0]["code"], "exclusion_operator_unsupported");
    assert_eq!(found[0]["range"]["start"]["line"], line_of(&text, "x*"));
    let answer = lsp.request(
        "opentide/compiledExclusions",
        json!({ "uri": file_uri(&fixture.rule()), "platform": "splunk" }),
    );
    let compiled: Vec<&str> = answer["result"]["variants"]
        .as_array()
        .unwrap()
        .iter()
        .map(|variant| variant["compiled"].as_str().unwrap())
        .collect();
    assert_eq!(
        compiled,
        ["index=main\n| search NOT ((dest=\"a\"))", "", "index=main"]
    );
}

/// Datadog's variants hold each of the block's queries with the entries, one
/// after another, and a fault is published once.
#[test]
fn datadog_shows_every_query_with_its_entries() {
    let entries = format!(
        "    exclusions:\n{}{}",
        entry(
            "fine",
            "alpha",
            "match: [{field: '@http.status_code', is: 204}]"
        ),
        entry("broken", "beta", "match: [{field: '@usr.name', is: bob}]"),
    );
    let text = format!(
        "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
         datadog:\n    status: PRODUCTION\n    queries:\n      - query: 'source:a'\n      \
         - query: 'source:b'\n    cases:\n      - condition: 'a > 0 || b > 0'\n{entries}"
    );
    let fixture = Fixture::new("datadog", &text);
    std::fs::write(
        fixture
            .root
            .join(".opentide/configurations/platforms/datadog.toml"),
        TENANTS,
    )
    .unwrap();
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let found = exclusion(&published);
    assert_eq!(found.len(), 1, "{published:?}");
    assert_eq!(found[0]["code"], "exclusion_operator_unsupported");
    assert_eq!(found[0]["range"]["start"]["line"], line_of(&text, "bob"));
    let answer = lsp.request(
        "opentide/compiledExclusions",
        json!({ "uri": file_uri(&fixture.rule()), "platform": "datadog" }),
    );
    let compiled: Vec<&str> = answer["result"]["variants"]
        .as_array()
        .unwrap()
        .iter()
        .map(|variant| variant["compiled"].as_str().unwrap())
        .collect();
    assert_eq!(
        compiled,
        [
            "(source:a) -((@http.status_code:204))\n(source:b) -((@http.status_code:204))",
            "",
            "source:a\nsource:b"
        ]
    );
}

/// A SentinelOne block writes its queries under `condition`: a fault of
/// `exclusions.toml` is on them, linked to its entry, for a single event and a
/// correlation.
#[test]
fn a_sentinel_one_fault_is_on_the_query_under_its_condition() {
    let long = "x".repeat(8150);
    for (name, condition, line, broken, compiled) in [
        (
            "s1-single",
            "type: Single Event\n      single_event:\n        query: a = 1\n".to_owned(),
            "query: a = 1",
            "field = \"dst.port.number\"\nis = \"443\"",
            "",
        ),
        (
            "s1-correlation",
            format!(
                "type: Correlation\n      correlation:\n        entity: Endpoint\n        \
                 match_in_order: false\n        time_window: 1h\n        sub_queries:\n          \
                 - query: a = 1\n            matches_required: 1\n          \
                 - query: b contains '{long}'\n            matches_required: 1\n"
            ),
            "sub_queries:",
            "field = \"endpoint.name\"\nis = \"lab\"",
            "(a = 1\n) AND !((endpoint.name = * AND endpoint.name in:anycase ('lab')))\n(b contains",
        ),
    ] {
        let text = format!(
            "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
             sentinel_one:\n    status: PRODUCTION\n    condition:\n      {condition}"
        );
        let fixture = Fixture::new(name, &text);
        std::fs::write(
            fixture
                .root
                .join(".opentide/configurations/platforms/sentinel_one.toml"),
            TENANTS,
        )
        .unwrap();
        let toml = format!(
            "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"o\"\n\
             expires = 2999-01-01\n[exclusions.conditions]\nrules = [\"{UUID}\"]\n\
             [[exclusions.match.sentinel_one]]\n{broken}\n"
        );
        std::fs::write(fixture.exclusions(), &toml).unwrap();
        let mut lsp = fixture.start();
        let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
        let found = exclusion(&published);
        let fault: Vec<_> = found
            .iter()
            .filter(|found| found["code"] != "exclusion_lifetime")
            .collect();
        assert_eq!(fault.len(), 1, "{name}: {published:?}");
        assert_eq!(
            fault[0]["range"]["start"]["line"],
            line_of(&text, line),
            "{name}: {published:?}"
        );
        assert_eq!(
            fault[0]["relatedInformation"][0]["location"]["range"]["start"]["line"],
            line_of(&toml, "match.sentinel_one"),
            "{name}: {published:?}"
        );
        let answer = lsp.request(
            "opentide/compiledExclusions",
            json!({ "uri": file_uri(&fixture.rule()), "platform": "sentinel_one" }),
        );
        let shown = answer["result"]["variants"][0]["compiled"]
            .as_str()
            .unwrap();
        assert!(shown.starts_with(compiled), "{name}: {shown}");
    }
}

/// A HarfangLab Sigma rule has no query of its own: a fault of
/// `exclusions.toml` is on its `condition`, linked to its entry, and what is
/// shown is the document deploy sends.
#[test]
fn a_harfanglab_fault_is_on_the_condition_of_its_sigma_rule() {
    let text = format!(
        "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
         harfanglab:\n    status: PRODUCTION\n    sigma:\n      logsource:\n        \
         category: process_creation\n        product: windows\n      selections:\n        \
         - name: s\n          field: Image\n          value: a.exe\n      condition: s\n"
    );
    for (name, field, faults, compiled) in [
        ("hl-fault", "Computer", 1, ""),
        (
            "hl-fine",
            "AgentHostname",
            0,
            "    opentide_exclusion_scanner:\n        AgentHostname: lab\n    \
             condition: (s) and not 1 of opentide_exclusion_*\n",
        ),
    ] {
        let fixture = Fixture::new(name, &text);
        std::fs::write(
            fixture
                .root
                .join(".opentide/configurations/platforms/harfanglab.toml"),
            TENANTS,
        )
        .unwrap();
        let toml = format!(
            "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"o\"\n\
             expires = 2999-01-01\n[exclusions.conditions]\nrules = [\"{UUID}\"]\n\
             [[exclusions.match.harfanglab]]\nfield = \"{field}\"\nis = \"lab\"\n"
        );
        std::fs::write(fixture.exclusions(), &toml).unwrap();
        let mut lsp = fixture.start();
        let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
        let found = exclusion(&published);
        let fault: Vec<_> = found
            .iter()
            .filter(|found| found["code"] != "exclusion_lifetime")
            .collect();
        assert_eq!(fault.len(), faults, "{name}: {published:?}");
        for fault in fault {
            assert_eq!(fault["code"], "exclusion_query");
            assert_eq!(
                fault["range"]["start"]["line"],
                line_of(&text, "condition: s")
            );
            assert_eq!(
                fault["relatedInformation"][0]["location"]["range"]["start"]["line"],
                line_of(&toml, "match.harfanglab"),
                "{published:?}"
            );
        }
        let answer = lsp.request(
            "opentide/compiledExclusions",
            json!({ "uri": file_uri(&fixture.rule()), "platform": "harfanglab" }),
        );
        let shown = answer["result"]["variants"][0]["compiled"]
            .as_str()
            .unwrap();
        assert!(shown.contains(compiled), "{name}: {shown}");
    }
}

/// An Elastic rule's variants show the filter its entries add; an `esql`
/// rule's show the query with them.
#[test]
fn elastic_shows_its_filter_or_its_esql() {
    let entries = format!(
        "    exclusions:\n{}",
        entry("fine", "alpha", "match: [{field: host.name, is: b}]"),
    );
    for (name, block, expected) in [
        (
            "elastic-filter",
            "    type: query\n    query: 'a: b'\n",
            [
                r#"{"meta":{"alias":"opentide exclusions","disabled":false,"negate":true,"type":"custom"},"query":{"bool":{"should":[{"bool":{"filter":[{"term":{"host.name":{"value":"b","case_insensitive":true}}}]}}],"minimum_should_match":1}}}"#,
                "a: b",
            ],
        ),
        (
            "elastic-esql",
            "    type: esql\n    query: FROM logs-*\n",
            [
                "FROM logs-*\n| WHERE NOT COALESCE((TO_LOWER(TO_STRING(host.name)) == \"b\"), false)",
                "FROM logs-*",
            ],
        ),
    ] {
        let text = format!(
            "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
             elastic:\n    status: PRODUCTION\n{block}{entries}"
        );
        let fixture = Fixture::new(name, &text);
        std::fs::write(
            fixture
                .root
                .join(".opentide/configurations/platforms/elastic.toml"),
            TENANTS,
        )
        .unwrap();
        let mut lsp = fixture.start();
        let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
        assert!(exclusion(&published).is_empty(), "{published:?}");
        let answer = lsp.request(
            "opentide/compiledExclusions",
            json!({ "uri": file_uri(&fixture.rule()), "platform": "elastic" }),
        );
        let compiled: Vec<&str> = answer["result"]["variants"]
            .as_array()
            .unwrap()
            .iter()
            .map(|variant| variant["compiled"].as_str().unwrap())
            .collect();
        assert_eq!(compiled, expected, "{name}");
    }
}

/// A Google SecOps rule's variants show its `events` with a line per entry.
#[test]
fn google_secops_shows_its_events_with_a_line_per_entry() {
    let entries = format!(
        "    exclusions:\n{}",
        entry(
            "fine",
            "alpha",
            "match: [{field: $e.principal.hostname, is: b}]"
        ),
    );
    let text = format!(
        "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
         google_secops:\n    status: PRODUCTION\n    events: |\n      \
         $e.metadata.event_type = \"USER_LOGIN\"\n    condition: $e\n{entries}"
    );
    let fixture = Fixture::new("secops-events", &text);
    std::fs::write(
        fixture
            .root
            .join(".opentide/configurations/platforms/google_secops.toml"),
        TENANTS,
    )
    .unwrap();
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    assert!(exclusion(&published).is_empty(), "{published:?}");
    let answer = lsp.request(
        "opentide/compiledExclusions",
        json!({ "uri": file_uri(&fixture.rule()), "platform": "google_secops" }),
    );
    let compiled: Vec<&str> = answer["result"]["variants"]
        .as_array()
        .unwrap()
        .iter()
        .map(|variant| variant["compiled"].as_str().unwrap())
        .collect();
    let base = "$e.metadata.event_type = \"USER_LOGIN\"";
    assert_eq!(
        compiled,
        [
            format!("{base}\nnot ($e.principal.hostname = \"b\" nocase)"),
            format!("{base}\n")
        ]
    );
}

#[test]
fn an_entry_that_would_add_alerts_points_at_the_text_of_the_rule() {
    let entries = format!(
        "    trigger:\n      operator: LessThan\n      threshold: 3\n    exclusions:\n{}",
        entry("scanner", "alpha", "match: [{field: Computer, is: a}]"),
    );
    let text = rule("SecurityEvent", &entries);
    let fixture = Fixture::new("adds-alerts", &text);
    std::fs::write(fixture.exclusions(), file("shared", UUID)).unwrap();
    let mut lsp = fixture.start();

    // On the rule's entry, at its `match`.
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let on_entry: Vec<&Value> = exclusion(&published)
        .into_iter()
        .filter(|d| d["range"]["start"]["line"] == line_of(&text, "match:"))
        .collect();
    assert_eq!(on_entry.len(), 1, "{published:?}");
    let found = on_entry[0];
    assert_eq!(found["code"], "exclusion_adds_alerts");
    let message = found["message"].as_str().unwrap();
    assert!(
        message.starts_with(&format!(
            "exclusion `scanner` cannot be applied to rule \"A\" ({UUID}): the rule has \
             `trigger.operator: LessThan`"
        )),
        "{message}"
    );
    assert!(
        message.contains(". Instead: move the test into the query"),
        "{message}"
    );
    let related = &found["relatedInformation"][0];
    assert_eq!(
        related["location"]["range"]["start"]["line"],
        line_of(&text, "operator: LessThan"),
        "{found:?}"
    );
    let operator = text
        .lines()
        .nth(usize::try_from(line_of(&text, "operator:")).unwrap())
        .unwrap();
    assert_eq!(
        related["location"]["range"]["start"]["character"],
        operator.find("LessThan").unwrap() as u64
    );

    // On the entry of the file, with the rule's text as related information.
    let shared = std::fs::read_to_string(fixture.exclusions()).unwrap();
    let published = open(&mut lsp, &fixture.exclusions(), "toml", &shared);
    let found = exclusion(&published);
    assert_eq!(found.len(), 1, "{published:?}");
    assert_eq!(found[0]["code"], "exclusion_adds_alerts");
    let message = found[0]["message"].as_str().unwrap();
    assert!(
        message.starts_with("exclusion `shared` of exclusions.toml cannot be applied to rule")
            && message.ends_with("; or leave the rule out of the entry's `rules` or `flags`."),
        "{message}"
    );
    assert_eq!(
        found[0]["relatedInformation"][0]["location"]["range"]["start"]["line"],
        line_of(&text, "operator: LessThan")
    );
}

/// The text the related information of the rule's `exclusion_adds_alerts`
/// marks, as `(line, start, end)`, for the `block` of `platform`.
fn marked(name: &str, platform: &str, block: &str) -> (String, (u64, u64, u64)) {
    let entry = entry("scanner", "alpha", "match: [{field: user.name, is: a}]");
    let text = format!(
        "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\nconfigurations:\n  \
         {platform}:\n    status: PRODUCTION\n{block}    exclusions:\n{entry}"
    );
    let fixture = Fixture::new(name, &text);
    std::fs::write(
        fixture.root.join(format!(
            ".opentide/configurations/platforms/{platform}.toml"
        )),
        TENANTS,
    )
    .unwrap();
    let mut lsp = fixture.start();
    let published = open(&mut lsp, &fixture.rule(), "opentide-yaml", &text);
    let found = published
        .iter()
        .find(|d| d["code"] == "exclusion_adds_alerts")
        .unwrap_or_else(|| panic!("{published:?}"));
    let range = &found["relatedInformation"][0]["location"]["range"];
    let at = |end: &str, key: &str| range[end][key].as_u64().unwrap();
    let place = (
        at("start", "line"),
        at("start", "character"),
        at("end", "character"),
    );
    (text, place)
}

/// Where `marked` starts in the line of `text` that holds `line`, as
/// [`marked`] reports it.
fn place(text: &str, line: &str, marked: &str) -> (u64, u64, u64) {
    let number = line_of(text, line);
    let written = text.lines().nth(usize::try_from(number).unwrap()).unwrap();
    let from = written.find(line).unwrap();
    let at = from
        + written
            .get(from..)
            .and_then(|rest| rest.find(marked))
            .unwrap();
    (number, at as u64, (at + marked.len()) as u64)
}

#[test]
fn the_related_text_is_the_one_the_refusal_is_about() {
    // `sum` is written inside the query string before it is a key.
    let datadog = "    detection: {method: threshold}\n    \
                   queries: [{name: a, query: \"@evt.name:resummarize\", sum: \"@bytes\"}]\n    \
                   cases: [{status: low, condition: a > 0}]\n";
    let (text, found) = marked("related-sum", "datadog", datadog);
    assert_eq!(found, place(&text, "sum: \"@bytes\"", "sum"));

    // The second case is the one that compares from above; the first one's
    // name is the same text.
    let datadog = "    queries: [{name: a, query: \"*\"}]\n    cases:\n      \
                   - {name: \"a < 1\", status: low, condition: a > 1}\n      \
                   - {status: high, condition: a < 1}\n";
    let (text, found) = marked("related-case", "datadog", datadog);
    assert_eq!(found, place(&text, "condition: a < 1", "a < 1"));

    // A string of the query holds what opens a missing event.
    let eql = "    type: eql\n    query: |\n      sequence by host.id\n        \
               [any where process.args == \"é ![\"]\n        \
               ![any where true]\n";
    let (text, found) = marked("related-eql", "elastic", eql);
    assert_eq!(found, place(&text, "![any where true]", "!["));
}
