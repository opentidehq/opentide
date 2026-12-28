//! A rule's exclusions in its module (`specs/mir.md`, "Lowering"; #4741), on every
//! query of the exclusions spec's goldens that has a lowering.
//!
//! What names the exclusions changes no meaning: the module is the compiled query's
//! ([`the_meaning_is_the_compiled_query_s`]), and without the exclusions' filters it is
//! the author's query's, places and all ([`the_rest_is_the_author_s_query`]). What the
//! filters take away is run on the specification's reference evaluator
//! ([`an_exclusion_takes_away_its_events`]).

#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use opentide_compile::exclusions::{
    Target, Written, excepted, filtered, named, read, written_with,
};
use opentide_compile::json::Json;
use opentide_core::stitched::{Piece, Stitched, Whose};
use opentide_lower::exclusions::Named;
use opentide_lower::session::Lowered;
use opentide_schema::objects::platform::harfanglab::document::sigma;
use opentide_schema::platforms::PlatformId;
use serde_json::{Value, json};

const FILES: [(PlatformId, &str); 12] = [
    (
        PlatformId::Crowdstrike,
        include_str!("fixtures/exclusions/crowdstrike.yaml"),
    ),
    (
        PlatformId::SentinelOne,
        include_str!("fixtures/exclusions/sentinel_one.yaml"),
    ),
    (
        PlatformId::Graylog,
        include_str!("fixtures/exclusions/graylog.yaml"),
    ),
    (
        PlatformId::CarbonBlackCloud,
        include_str!("fixtures/exclusions/carbon_black_cloud.yaml"),
    ),
    // Its ES|QL rules: the others take their exclusions as a filter.
    (
        PlatformId::Elastic,
        include_str!("fixtures/exclusions/elastic.yaml"),
    ),
    (
        PlatformId::Exabeam,
        include_str!("fixtures/exclusions/exabeam.yaml"),
    ),
    (
        PlatformId::Sentinel,
        include_str!("fixtures/exclusions/sentinel.yaml"),
    ),
    (
        PlatformId::MicrosoftDefender,
        include_str!("fixtures/exclusions/microsoft_defender.yaml"),
    ),
    (
        PlatformId::Splunk,
        include_str!("fixtures/exclusions/splunk.yaml"),
    ),
    (
        PlatformId::Datadog,
        include_str!("fixtures/exclusions/datadog.yaml"),
    ),
    (
        PlatformId::GoogleSecops,
        include_str!("fixtures/exclusions/google_secops.yaml"),
    ),
    (
        PlatformId::Harfanglab,
        include_str!("fixtures/exclusions/harfanglab.yaml"),
    ),
];

/// The Sigma document of a rule whose `detection` is this map, as deploy writes it.
fn sigma_document(detection: &serde_json::Value) -> String {
    let mut selections = Vec::new();
    for (name, fields) in detection.as_object().unwrap() {
        for (key, value) in fields.as_object().into_iter().flatten() {
            let mut key = key.split('|');
            selections.push(serde_json::json!({
                "name": name,
                "field": key.next(),
                "modifiers": key.collect::<Vec<_>>(),
                "value": value,
            }));
        }
    }
    let sigma = serde_json::json!({
        "logsource": { "category": "network_connection", "product": "windows" },
        "selections": selections,
        "condition": detection["condition"],
    });
    let rule = serde_json::json!({ "configurations": { "harfanglab": { "sigma": sigma } } });
    let rule = opentide_schema::node::load(&rule.to_string()).unwrap();
    let mut document = String::new();
    sigma::write(rule.root_node().unwrap(), None, &mut document).unwrap();
    document
}

/// A golden's base as text: for HarfangLab, whose goldens are the `detection`,
/// the document that has it.
fn base_text(platform: PlatformId, base: &Value) -> String {
    if platform == PlatformId::Harfanglab {
        return sigma_document(base);
    }
    base.as_str().unwrap().to_owned()
}

fn lower(platform: PlatformId, query: &str) -> Lowered {
    let lowered = match platform {
        PlatformId::Sentinel => opentide_lower::kql::lower(query, opentide_kql::Dialect::Sentinel),
        PlatformId::MicrosoftDefender => {
            opentide_lower::kql::lower(query, opentide_kql::Dialect::Defender)
        }
        PlatformId::Splunk => {
            opentide_lower::spl::lower(query, &opentide_lower::spl::Context::default())
        }
        PlatformId::Datadog => {
            opentide_lower::datadog::lower(query, opentide_datadog::Profile::Rule)
        }
        PlatformId::Exabeam => {
            opentide_lower::exabeam::lower(query, opentide_exabeam::Profile::Rule)
        }
        PlatformId::Graylog | PlatformId::CarbonBlackCloud => {
            let context = opentide_lower::lucene::Context {
                dialect: if platform == PlatformId::Graylog {
                    opentide_lucene::Dialect::Graylog
                } else {
                    opentide_lucene::Dialect::CarbonBlack
                },
                ..opentide_lower::lucene::Context::default()
            };
            opentide_lower::lucene::lower(query, context)
        }
        PlatformId::Elastic => {
            opentide_lower::esql::lower(query, opentide_lower::esql::Context::default())
        }
        PlatformId::Crowdstrike => {
            opentide_lower::cql::lower(query, &opentide_lower::cql::Definitions::default())
        }
        PlatformId::SentinelOne => opentide_lower::s1ql::lower(query),
        PlatformId::GoogleSecops => opentide_lower::yaral::lower(query),
        PlatformId::Harfanglab => {
            let context = opentide_lower::sigma::Context {
                dialect: opentide_sigma::Dialect::HarfangLab,
                files: &[],
            };
            opentide_lower::sigma::lower(query, &context)
        }
        other => panic!("{} has no lowering here", other.as_str()),
    }
    .unwrap_or_else(|error| panic!("{query}: {error}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered
}

/// `base` with `entries`, the last of them of the file when `last_is_shared`.
fn written(
    platform: PlatformId,
    base: &str,
    entries: &Value,
    last_is_shared: bool,
) -> Option<Written> {
    let block = match platform {
        PlatformId::Elastic => Json::object([("type", Json::str("esql"))]),
        PlatformId::Exabeam => Json::object([("sequences", Json::Array(Vec::new()))]),
        PlatformId::GoogleSecops => Json::object([("condition", Json::str("$e"))]),
        PlatformId::Datadog => Json::object([(
            "cases",
            Json::Array(vec![Json::object([("condition", Json::str("a > 0"))])]),
        )]),
        _ => Json::object(Vec::<(String, Json)>::new()),
    };
    written_in(platform, &block, base, entries, last_is_shared)
}

/// [`written`] for a rule whose block is this.
fn written_in(
    platform: PlatformId,
    block: &Json,
    base: &str,
    entries: &Value,
    last_is_shared: bool,
) -> Option<Written> {
    let mut entries = entries.clone();
    for entry in entries.as_array_mut().unwrap() {
        entry["reason"] = "r".into();
        entry["owner"] = "o".into();
    }
    let mut own = read(Some(&Json::from(&entries)), platform).ok()?;
    let shared: Vec<_> = if last_is_shared {
        own.pop().into_iter().collect()
    } else {
        Vec::new()
    };
    let target = Target::of(platform, Some(block), "r");
    let date = jiff::civil::date(2026, 12, 23);
    written_with(base, &own, &shared, &target, "contoso", date).ok()
}

/// What stands before the `events` of a YARA-L rule.
const HEAD: &str = "rule r {\nevents:\n";
/// What stands after those of a Google SecOps golden.
const TAIL: &str = "\nmatch:\n$host over 5m\ncondition:\n$e\n}\n";

/// A golden's query as its language reads it: a whole rule for YARA-L.
fn whole(platform: PlatformId, base: &str, tail: &str, written: Written) -> (String, Written) {
    if platform != PlatformId::GoogleSecops {
        return (base.to_owned(), written);
    }
    let own = format!("{HEAD}{base}{tail}");
    let mut text = Stitched::around(&own).query(0, HEAD.len());
    let mut at = 0;
    for Piece { start, end, of } in written.pieces {
        text = text.glue(written.query.get(at..start).unwrap());
        text = match of {
            Whose::Query(from) => text.query(HEAD.len() + from, HEAD.len() + from + end - start),
            Whose::Entry(entry) => text.entry(entry, written.query.get(start..end).unwrap()),
        };
        at = end;
    }
    let (query, pieces) = text.query(HEAD.len() + base.len(), own.len()).done();
    let entries = written.entries;
    (
        own,
        Written {
            query,
            pieces,
            entries,
        },
    )
}

struct Case {
    name: String,
    platform: PlatformId,
    /// The author's query.
    base: String,
    written: Written,
    /// The module of the text that deploy sends.
    sealed: Value,
    named: Named,
}

/// Every golden that compiles, with its entries all of the rule and with the last one of
/// the file.
fn cases() -> Vec<Case> {
    let mut all = Vec::new();
    for (platform, file) in FILES {
        let document = opentide_schema::node::load(file).unwrap();
        let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
        let before = all.len();
        for case in goldens["cases"].as_array().unwrap() {
            if platform == PlatformId::Elastic && case["part"] != "esql" {
                continue;
            }
            // A rule that takes no exclusion has an empty base.
            let own = case.get("base").filter(|base| **base != "");
            let base = &base_text(platform, own.unwrap_or(&goldens["base"]));
            for last_is_shared in [false, true] {
                // An entry of the file has a `match`, never a `raw`.
                let last = case["exclusions"].as_array().unwrap().last().unwrap();
                if last_is_shared && last.get("raw").is_some() {
                    continue;
                }
                let Some(found) = written(platform, base, &case["exclusions"], last_is_shared)
                else {
                    continue;
                };
                let (base, written) = whole(platform, base, TAIL, found);
                let lowered = lower(platform, &written.query);
                let sealed = value(&lowered);
                let named = named(lowered, &written).unwrap();
                all.push(Case {
                    name: format!("{}/{}", platform.as_str(), case["name"]),
                    platform,
                    base,
                    written,
                    sealed,
                    named,
                });
            }
        }
        assert!(all.len() > before + 8, "{}", platform.as_str());
    }
    all
}

fn value(lowered: &Lowered) -> Value {
    serde_json::from_str(&lowered.module.write()).unwrap()
}

fn is_data(key: &str) -> bool {
    matches!(key, "const" | "example" | "empty")
}

/// Calls `see` with each object of a module, the outer first.
fn objects<'v>(part: &'v Value, see: &mut impl FnMut(&'v serde_json::Map<String, Value>)) {
    match part {
        Value::Array(all) => all.iter().for_each(|one| objects(one, see)),
        Value::Object(members) => {
            see(members);
            for (key, one) in members {
                if !is_data(key) {
                    objects(one, see);
                }
            }
        }
        _ => {}
    }
}

/// The part without what has no meaning, a chain of filters as one whose tests are in
/// the order that they run in.
fn meaning(part: &Value) -> Value {
    fn tests(test: &Value, into: &mut Vec<Value>) {
        match test.get("all").and_then(Value::as_array) {
            Some(all) => all.iter().for_each(|one| tests(one, into)),
            None => into.push(test.clone()),
        }
    }
    match part {
        Value::Array(all) => all.iter().map(meaning).collect(),
        Value::Object(members) => {
            let mut made: serde_json::Map<String, Value> = members
                .iter()
                .filter(|(key, _)| !matches!(key.as_str(), "at" | "via" | "from"))
                .map(|(key, one)| {
                    let one = if is_data(key) {
                        one.clone()
                    } else {
                        meaning(one)
                    };
                    (key.clone(), one)
                })
                .collect();
            if made.get("node") == Some(&json!("filter")) {
                let mut all = Vec::new();
                if made["input"]["node"] == "filter" {
                    tests(&made["input"]["where"], &mut all);
                    made["input"] = made["input"]["input"].clone();
                }
                tests(&made["where"], &mut all);
                made["where"] = json!({ "all": all });
            }
            Value::Object(made)
        }
        other => other.clone(),
    }
}

/// The exclusions a part names, `(name, home)`.
fn names(members: &serde_json::Map<String, Value>) -> Vec<(String, String)> {
    let via = members.get("via").and_then(Value::as_array);
    via.into_iter()
        .flatten()
        .filter_map(|step| {
            let name = step["name"].as_str()?.strip_prefix("exclusion::")?;
            Some((name.to_owned(), step["definition"].as_str()?.to_owned()))
        })
        .collect()
}

#[test]
fn the_meaning_is_the_compiled_query_s() {
    for case in cases() {
        let named = value(&case.named.lowered);
        assert_eq!(
            meaning(&named),
            meaning(&case.sealed),
            "{}: {}",
            case.name,
            case.written.query
        );
    }
}

/// Each entry is named on a filter of the rule and on the part of its test that the
/// entry gives, and neither they nor what is in them has a place.
#[test]
fn every_exclusion_is_named() {
    for case in cases() {
        let module = value(&case.named.lowered);
        let expected: Vec<(String, String)> = case
            .written
            .entries
            .iter()
            .map(|(home, name)| {
                let home = if *home == opentide_compile::exclusions::RULE_SOURCE {
                    "rule"
                } else {
                    "workspace"
                };
                (name.clone(), home.to_owned())
            })
            .collect();
        let (mut on_filters, mut on_tests) = (Vec::new(), Vec::new());
        objects(&module, &mut |members| {
            let of = names(members);
            if let Some(at) = members.get("at") {
                let end = usize::try_from(at[1].as_u64().unwrap()).unwrap();
                assert!(end <= case.base.len(), "{}: {members:?}", case.name);
                assert!(of.is_empty(), "{}: {members:?}", case.name);
            }
            if of.is_empty() {
                return;
            }
            if members.get("node") == Some(&json!("filter")) {
                // The engine's own: a context table without rows gives no alert at all.
                let engine = LOOKUPS.contains(&case.name.as_str()) && members["from"] == "engine";
                assert!(engine || members["from"] == "rule", "{}", case.name);
                on_filters.extend(of);
                objects(&members["where"], &mut |inner| {
                    assert_eq!(inner.get("at"), None, "{}: {inner:?}", case.name);
                });
            } else if !members.contains_key("node") {
                on_tests.extend(of);
            }
        });
        for found in [&mut on_filters, &mut on_tests] {
            found.sort();
            found.dedup();
            assert_eq!(*found, expected, "{}\n{module}", case.name);
        }
        assert_eq!(case.named.left_out, [], "{}", case.name);
    }
}

/// It is proved that naming the exclusions keeps the rows of each case here of a language
/// of expressions, but for those that look a value up in a context table.
#[test]
fn what_naming_keeps_is_proved_of_the_languages_of_expressions() {
    for case in cases() {
        if matches!(
            case.platform,
            PlatformId::Graylog
                | PlatformId::CarbonBlackCloud
                | PlatformId::Datadog
                | PlatformId::Harfanglab
                | PlatformId::SentinelOne
                | PlatformId::Exabeam
        ) {
            let looks_up = LOOKUPS.contains(&case.name.as_str());
            assert_eq!(case.named.same_rows, !looks_up, "{}", case.name);
        }
    }
}

/// The cases with an entry that looks a value up in a context table. The entry, and a
/// filter of the engine's own that asks whether the table is filled, read a count of the
/// table's rows (`scalar`), which the proof does not take for the same in every place.
const LOOKUPS: [&str; 2] = [
    "exabeam/\"raw\"",
    "exabeam/\"raw-context-table-beside-another\"",
];

/// The module without the filters that name an exclusion.
fn without_exclusions(part: &Value) -> Value {
    match part {
        Value::Array(all) => all.iter().map(without_exclusions).collect(),
        Value::Object(members) => {
            if members.get("node") == Some(&json!("filter")) && !names(members).is_empty() {
                return without_exclusions(&members["input"]);
            }
            members
                .iter()
                .map(|(key, one)| (key.clone(), without_exclusions(one)))
                .collect()
        }
        other => other.clone(),
    }
}

/// The module without the maps that give a column its default, which a language writes
/// for each column that a query reads, an exclusion's too.
fn without_defaults(part: &Value) -> Value {
    match part {
        Value::Array(all) => all.iter().map(without_defaults).collect(),
        Value::Object(members) => {
            let defaults = members
                .get("set")
                .and_then(Value::as_array)
                .is_some_and(|set| {
                    !set.is_empty() && set.iter().all(|pair| pair[1]["call"] == "coalesce")
                });
            if members.get("node") == Some(&json!("map")) && defaults {
                return without_defaults(&members["input"]);
            }
            members
                .iter()
                .map(|(key, one)| (key.clone(), without_defaults(one)))
                .collect()
        }
        other => other.clone(),
    }
}

/// `1 of them` reads the selections an exclusion adds too, so the author's part is written
/// longer. It means the same: what such a selection matches is then taken out.
const ONE_OF_THEM: &str = "harfanglab/\"one-of-them\"";

/// Without the exclusions the module is the one the author's query lowers to, with the
/// same places.
#[test]
fn the_rest_is_the_author_s_query() {
    for case in cases()
        .into_iter()
        .filter(|case| !LOOKUPS.contains(&case.name.as_str()))
        .filter(|case| case.name != ONE_OF_THEM)
    {
        let own = lower(case.platform, &case.base);
        let expected: Vec<_> = own.left_out.iter().map(|one| one.at).collect();
        let found: Vec<_> = case
            .named
            .lowered
            .left_out
            .iter()
            .map(|one| one.at)
            .collect();
        assert_eq!(found, expected, "{}", case.name);
        assert_eq!(
            without_defaults(&without_exclusions(&value(&case.named.lowered))),
            without_defaults(&value(&own)),
            "{}",
            case.name
        );
    }
}

/// With no entry the module is the author's query's, as it is.
#[test]
fn no_exclusion_changes_nothing() {
    for (platform, file) in FILES {
        if matches!(platform, PlatformId::GoogleSecops | PlatformId::Elastic) {
            continue;
        }
        let document = opentide_schema::node::load(file).unwrap();
        let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
        let base = &base_text(platform, &goldens["base"]);
        let own = lower(platform, base);
        let expected = value(&own);
        let found = named(own, &Written::alone(base)).unwrap();
        assert_eq!(value(&found.lowered), expected, "{}", platform.as_str());
    }
}

/// A name of the query that an exclusion calls: what it stands for has its place in the
/// query, and the call the exclusion's name.
#[test]
fn an_exclusion_calls_a_name_of_the_query() {
    let base = "let Lab = \"x\";\nT\n| where a == 1";
    let entries = json!([{ "name": "lab", "raw": "| where h == Lab" }]);
    let written = written(PlatformId::Sentinel, base, &entries, false).unwrap();
    let lowered = lower(PlatformId::Sentinel, &written.query);
    let module = value(&named(lowered, &written).unwrap().lowered);
    let main = &module["plans"]["main"];
    let entry = json!([{ "name": "exclusion::lab", "definition": "rule" }]);
    assert_eq!((&main["from"], &main["via"]), (&json!("rule"), &entry));
    let test = &main["where"];
    assert_eq!(test["via"], entry, "{main}");
    let at = base.find("\"x\"").unwrap();
    assert_eq!(
        test["values"][0],
        json!({
            "const": "x",
            "at": [at, at + 3],
            "via": [{ "name": "let::Lab", "definition": "query" }],
        }),
        "{main}"
    );
}

/// What `events` leave of `query` with `entries`: the ids of the rows, or the rows.
fn runs(
    name: &str,
    platform: PlatformId,
    (base, tail): (&str, &str),
    entries: &Value,
    events: &Value,
    gives: (&str, Value),
) -> Value {
    let found = written(platform, base, entries, false).unwrap();
    let (_, found) = whole(platform, base, tail, found);
    let named = named(lower(platform, &found.query), &found).unwrap();
    run(name, &named.lowered, events, gives)
}

/// A case of the reference evaluator: what `events` give a module.
fn run(name: &str, lowered: &Lowered, events: &Value, gives: (&str, Value)) -> Value {
    let events: Vec<Value> = events
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(n, fields)| {
            json!({
                "id": format!("{n}"),
                "source": "events",
                "time": format!("2026-01-01T00:00:{n:02}Z"),
                "fields": fields,
            })
        })
        .collect();
    let mut case = json!({
        "name": name,
        "module": value(lowered),
        "trace": { "now": "2026-01-02T00:00:00Z", "events": events },
        "environment": {},
    });
    case[gives.0] = gives.1;
    case
}

/// An event that an entry matches is gone, in any letter case; one without the field, or
/// with another value, stays.
#[test]
fn an_exclusion_takes_away_its_events() {
    let one = |field: &str, value: &str| json!([{ "name": "x", "match": [{ "field": field, "is": [value] }] }]);
    let two = |field: &str| {
        json!([
            { "name": "x", "match": [{ "field": field, "is": ["build-01"] }] },
            { "name": "y", "match": [{ "field": field, "starts_with": "scan-" }] },
        ])
    };
    let hosts = |field: &str| {
        json!([
            { field: "BUILD-01", "k": "v" },
            { field: "build-02", "k": "v" },
            { "k": "v" },
            { field: "Scan-7", "k": "v" },
            { field: "other", "k": "w" },
        ])
    };
    let ids = |all: &[&str]| ("ids", json!(all));
    let kql = ("events | where k == \"v\"", "");
    let spl = ("k=v", "");
    // Three logins from a host raise the alert: the entry is below the count.
    let yaral = (
        "$e.principal.hostname = $h",
        "\nmatch:\n$h by 1h\ncondition:\n#e > 2\n}\n",
    );
    let logins = json!([
        { "principal.hostname": "a", "principal.user.userid": "SVC" },
        { "principal.hostname": "a", "principal.user.userid": "x" },
        { "principal.hostname": "a", "principal.user.userid": "y" },
        { "principal.hostname": "b", "principal.user.userid": "svc" },
        { "principal.hostname": "b", "principal.user.userid": "x" },
        { "principal.hostname": "b", "principal.user.userid": "y" },
        { "principal.hostname": "b" },
    ]);
    let alert = json!([{
        "h": "b",
        "window_start": "2026-01-01T00:00:00Z",
        "window_end": "2026-01-01T01:00:00Z",
    }]);
    let ports = json!([
        { "@k": "v", "@p": 443 },
        { "@k": "v", "@p": 80 },
        { "@k": "v" },
        { "@k": "w", "@p": 80 },
    ]);
    let cases = [
        runs(
            "kql",
            PlatformId::Sentinel,
            kql,
            &one("h", "build-01"),
            &hosts("h"),
            ids(&["1", "2", "3"]),
        ),
        runs(
            "kql, two",
            PlatformId::Sentinel,
            kql,
            &two("h"),
            &hosts("h"),
            ids(&["1", "2"]),
        ),
        runs(
            "spl",
            PlatformId::Splunk,
            spl,
            &one("h", "build-01"),
            &hosts("h"),
            ids(&["1", "2", "3"]),
        ),
        runs(
            "spl, two",
            PlatformId::Splunk,
            spl,
            &two("h"),
            &hosts("h"),
            ids(&["1", "2"]),
        ),
    ];
    let port = json!([{ "name": "x", "match": [{ "field": "@p", "is": [443] }] }]);
    let user = one("$e.principal.user.userid", "svc");
    let more = [
        runs(
            "datadog",
            PlatformId::Datadog,
            ("@k:v", ""),
            &port,
            &ports,
            ids(&["1", "2"]),
        ),
        runs(
            "yaral",
            PlatformId::GoogleSecops,
            yaral,
            &user,
            &logins,
            ("rows", alert),
        ),
    ];
    let wrong = evaluate(&[cases.as_slice(), more.as_slice()].concat());
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The queries of an Elastic rule that takes `filters`: its type, its language and one
/// with more than one source.
const FILTERED: [(&str, &str, &str); 4] = [
    (
        "query",
        "kuery",
        "process.name: cmd.exe and not user.name: a*",
    ),
    (
        "query",
        "lucene",
        "process.name:cmd.exe AND NOT user.name:a*",
    ),
    ("eql", "eql", "process where process.name == \"cmd.exe\""),
    (
        "eql",
        "eql",
        "sequence by host.id with maxspan=5m [process where process.name == \"a\"] \
         ![process where process.name == \"b\"] [network where true]",
    ),
];

/// Indices whose fields have the types of ECS.
const ECS: &[&str] = &["logs-*"];

fn elastic(language: &str, query: &str, indices: &[&str]) -> Lowered {
    use opentide_lower::{eql, kuery, lucene};
    let lowered = match language {
        "kuery" => {
            let reader = kuery::Reader::Kibana;
            kuery::lower(query, kuery::Context { indices, reader })
        }
        "lucene" => {
            let dialect = opentide_lucene::Dialect::Elastic;
            lucene::lower(query, lucene::Context { indices, dialect })
        }
        "eql" => {
            let context = eql::Context {
                indices,
                ..eql::Context::default()
            };
            eql::lower(query, context)
        }
        other => panic!("{other}"),
    };
    lowered.unwrap_or_else(|error| panic!("{query}: {error}"))
}

/// The filter that deploy writes for `entries` in an Elastic rule of a type. It does not
/// depend on the query, but deploy refuses an entry that may add alerts, as one of a
/// sequence with a missing event does: the query here is one that it never refuses.
fn filter(kind: &str, entries: &Value, last_is_shared: bool) -> Option<Written> {
    let query = if kind == "eql" {
        "any where true"
    } else {
        "a: b"
    };
    let block = Json::object([("type", Json::str(kind)), ("query", Json::str(query))]);
    let platform = PlatformId::Elastic;
    written_in(platform, &block, query, entries, last_is_shared)
}

/// The exclusions of an Elastic rule that takes `filters` are a filter of the rule on
/// each source of its query, each entry by its name, and the rest is the query's.
#[test]
fn a_filter_is_on_every_source() {
    let file = include_str!("fixtures/exclusions/elastic.yaml");
    let document = opentide_schema::node::load(file).unwrap();
    let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    let mut ran = 0;
    for case in goldens["cases"].as_array().unwrap() {
        if case["part"] == "esql" {
            continue;
        }
        for (kind, language, query) in FILTERED {
            for (indices, shared) in [(ECS, false), (&[][..], true)] {
                let raw = |entry: &Value| entry.get("raw").is_some();
                if shared && case["exclusions"].as_array().unwrap().iter().any(raw) {
                    continue;
                }
                let Some(written) = filter(kind, &case["exclusions"], shared) else {
                    continue;
                };
                let name = format!("{} {query} {indices:?}", case["name"]);
                let own = value(&elastic(language, query, indices));
                let found = filtered(elastic(language, query, indices), &written, indices);
                let found = value(&found.unwrap());
                assert_eq!(without_exclusions(&found), own, "{name}");
                let (mut sources, mut filters) = (0, 0);
                let mut on_tests = Vec::new();
                let expected: Vec<(String, String)> = written
                    .entries
                    .iter()
                    .enumerate()
                    .map(|(n, (_, name))| {
                        let last = shared && n + 1 == written.entries.len();
                        let home = if last { "workspace" } else { "rule" };
                        (name.clone(), home.to_owned())
                    })
                    .collect();
                objects(&found, &mut |members| {
                    let of = names(members);
                    sources += usize::from(members.get("node") == Some(&json!("source")));
                    if of.is_empty() {
                        return;
                    }
                    assert_eq!(members.get("at"), None, "{name}");
                    if members.get("node") == Some(&json!("filter")) {
                        assert_eq!(members["from"], "rule", "{name}");
                        assert_eq!(members["input"]["node"], "source", "{name}");
                        assert_eq!(of, expected, "{name}");
                        filters += 1;
                    } else {
                        on_tests.extend(of);
                    }
                });
                assert_eq!(filters, sources, "{name}");
                assert_eq!(sources, if query.contains('!') { 3 } else { 1 }, "{name}");
                assert_eq!(on_tests, vec![expected; sources].concat(), "{name}");
                ran += 1;
            }
        }
    }
    assert!(ran > 80, "{ran}");
}

/// A field of ECS is compared as its type is, and of another nobody knows whether it is
/// cut into words.
#[test]
fn a_filter_reads_a_field_as_its_type() {
    let test_of = |indices: &[&str], conditions: Value| {
        let entries = json!([{ "name": "x", "match": conditions }]);
        let written = filter("query", &entries, false).unwrap();
        let lowered = filtered(elastic("kuery", "a: b", indices), &written, indices);
        let mut test =
            value(&lowered.unwrap())["plans"]["main"]["input"]["where"]["not"]["settle"].take();
        test.as_object_mut().unwrap().remove("via").unwrap();
        test
    };
    let one =
        |field: &str, operator: &str, value: Value| json!([{ "field": field, operator: value }]);
    let host = json!({ "field": "host.name" });
    assert_eq!(
        test_of(ECS, one("host.name", "is", json!("Build-01"))),
        json!({
            "test": host, "op": "eq", "values": [{ "const": "Build-01" }],
            "case": "ascii", "missing": false,
        })
    );
    assert_eq!(
        test_of(ECS, one("host.name", "contains", json!("a*b?"))),
        json!({
            "test": host, "op": "glob", "values": [{ "const": "*a\\*b\\?*" }],
            "case": "ascii", "wildcards": "*?", "missing": false,
        })
    );
    assert_eq!(
        test_of(ECS, one("source.ip", "cidr", json!("10.0.0.0/8"))),
        json!({
            "test": { "field": "source.ip" }, "op": "cidr",
            "values": [{ "const": "10.0.0.0/8" }], "missing": false,
        })
    );
    assert_eq!(
        test_of(ECS, one("destination.port", "is", json!(443))),
        json!({
            "test": { "field": "destination.port" }, "op": "eq",
            "values": [{ "const": 443 }], "missing": false,
        })
    );
    let unknown = test_of(ECS, one("acme.tag", "starts_with", json!("lab-")));
    assert_eq!(unknown["id"], "kuery:mapping:acme.tag", "{unknown}");
    assert_eq!(unknown["open"][0]["op"], "glob", "{unknown}");
}

/// What a filter takes away: below a sequence, and at the step of an event that must be
/// missing, where it takes away the one that would have stopped the alert.
#[test]
fn a_filter_takes_away_its_events() {
    let case = |name: &str, (kind, language, query): (&str, &str, &str), entries, events, ids| {
        let written = filter(kind, &entries, false).unwrap();
        let lowered = filtered(elastic(language, query, ECS), &written, ECS).unwrap();
        let mut case = run(name, &lowered, &events, ids);
        for event in case["trace"]["events"].as_array_mut().unwrap() {
            event["source"] = ECS[0].into();
        }
        case
    };
    let entries = json!([
        { "name": "x", "match": [{ "field": "host.name", "is": ["build-01"] }] },
        { "name": "y", "match": [
            { "field": "host.name", "starts_with": "scan-" },
            { "field": "source.port", "is": 443 },
        ] },
    ]);
    let event = |host: Value, port: u32| json!({ "host.name": host, "source.port": port, "process.name": "a", "event.category": "process" });
    let events = json!([
        event(json!("BUILD-01"), 1),
        event(json!("build-02"), 1),
        event(Value::Null, 443),
        event(json!("Scan-7"), 443),
        event(json!("Scan-7"), 80),
        event(json!(["x", "Build-01"]), 1),
    ]);
    let kept = || ("ids", json!(["1", "2", "4"]));
    let step = |name: &str, user: &str| json!({ "event.category": "process", "process.name": name, "user.name": user, "host.name": user });
    let office = json!([{ "name": "office", "match": [{ "field": "user.name", "is": "office" }] }]);
    let sequence = "sequence with maxspan=5m [process where process.name == \"off\"] \
                    ![process where process.name == \"on\"]";
    let cases = [
        case(
            "kuery",
            ("query", "kuery", "process.name: a"),
            entries.clone(),
            events.clone(),
            kept(),
        ),
        case(
            "lucene",
            ("query", "lucene", "process.name:a"),
            entries.clone(),
            events.clone(),
            kept(),
        ),
        case(
            "eql",
            ("eql", "eql", "process where process.name == \"a\""),
            entries,
            events,
            kept(),
        ),
        case(
            "stopped",
            ("eql", "eql", sequence),
            office.clone(),
            json!([step("off", "ann"), step("on", "bob")]),
            ("ids", json!([])),
        ),
        case(
            "not stopped",
            ("eql", "eql", sequence),
            office,
            json!([step("off", "ann"), step("on", "office")]),
            ("ids", json!(["0"])),
        ),
    ];
    let wrong = evaluate(&cases);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The exclusions of a Sysdig rule are a filter of the rule around its condition's
/// module, each by its name, and take away what Falco's exceptions do.
#[test]
fn an_exception_is_a_filter_of_the_rule() {
    let file = include_str!("fixtures/exclusions/sysdig.yaml");
    let document = opentide_schema::node::load(file).unwrap();
    let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    let mut ran = std::collections::BTreeMap::new();
    for case in goldens["cases"].as_array().unwrap() {
        // The condition of the rule that a tuning changes is not in the workspace.
        let source = case["part"].as_str().unwrap_or("syscall");
        if source == "tuning" {
            continue;
        }
        let base = case.get("base").unwrap_or(&goldens["base"]);
        let Some(written) = exceptions(source, base, &case["exclusions"]) else {
            assert!(case.get("refused").is_some(), "{}", case["name"]);
            continue;
        };
        assert_eq!(case.get("refused"), None, "{}", case["name"]);
        let own = value(&falco(source, None));
        let found = value(&falco(source, Some(&written)));
        let main = &found["plans"]["main"];
        assert_eq!(main["input"], own["plans"]["main"], "{}", case["name"]);
        assert_eq!(main["from"], "rule", "{}", case["name"]);
        let expected: Vec<(String, String)> = written
            .entries
            .iter()
            .map(|(_, name)| (name.clone(), "rule".to_owned()))
            .collect();
        assert_eq!(names(main.as_object().unwrap()), expected);
        let mut on_tests = Vec::new();
        objects(&main["where"], &mut |members| {
            assert_eq!(members.get("at"), None, "{}", case["name"]);
            on_tests.extend(names(members));
        });
        assert_eq!(on_tests, expected, "{}", case["name"]);
        *ran.entry(source).or_insert(0) += 1;
    }
    assert!(ran["syscall"] > 8, "{ran:?}");
    assert_eq!((ran["windows"], ran["awscloudtrail"]), (3, 1), "{ran:?}");
}

/// The exceptions that deploy writes for `entries` on a rule of this event source, which
/// has the exceptions `base` of its own.
fn exceptions(source: &str, base: &Value, entries: &Value) -> Option<Written> {
    let block = json!({ "source": source, "exceptions": base });
    written_in(PlatformId::Sysdig, &Json::from(&block), "", entries, false)
}

/// The module of a Falco condition on this event source, with these exceptions.
fn falco(source: &str, written: Option<&Written>) -> Lowered {
    let query = match source {
        "windows" => "evt.type = PROCESS_CREATE",
        "awscloudtrail" => "ct.name = CreateUser",
        _ => "evt.type = execve and not container.name startswith a",
    };
    let definitions = opentide_lower::falco::Definitions {
        source: source.to_owned(),
        ..opentide_lower::falco::Definitions::default()
    };
    let lowered = opentide_lower::falco::lower(query, &definitions).unwrap();
    match written {
        Some(written) => excepted(lowered, written, &definitions).unwrap(),
        None => lowered,
    }
}

/// An exception takes away the events that its entry matches, in any letter case, on each
/// event source: a Windows rule's is written as an upper-case text in quotes.
#[test]
fn an_exception_takes_away_its_events() {
    let case = |source: &str, entries: Value, events: &Value, ids: Value| {
        let lowered = falco(
            source,
            Some(&exceptions(source, &json!([]), &entries).unwrap()),
        );
        let mut case = run(source, &lowered, events, ("ids", ids));
        for event in case["trace"]["events"].as_array_mut().unwrap() {
            event["source"] = source.into();
        }
        case
    };
    let container = |name: &str, process: &str| json!({ "evt.type": "execve", "container.name": name, "proc.name": process });
    let process = |line: &str| json!({ "evt.type": "PROCESS_CREATE", "proc.cmdline": line });
    let user = |name: &str| json!({ "ct.name": "CreateUser", "ct.user": name });
    let cases = [
        case(
            "syscall",
            json!([
                { "name": "x", "match": [{ "field": "container.name", "is": "build-01" }] },
                { "name": "y", "match": [
                    { "field": "container.name", "starts_with": "scan-" },
                    { "field": "proc.name", "contains": "NMAP" },
                ] },
            ]),
            &json!([
                container("BUILD-01", "x"),
                container("build-02", "x"),
                container("Scan-7", "nmap"),
                container("Scan-7", "sh"),
                container("app", "nmap"),
            ]),
            json!(["1", "3"]),
        ),
        case(
            "windows",
            json!([{ "name": "x", "match": [
                { "field": "proc.cmdline", "contains": "Program Files\\Sysmon" },
            ] }]),
            &json!([
                process("\"C:\\Program Files\\Sysmon\\a.exe\" -c"),
                process("c:\\program files\\SYSMON64.exe"),
                process("C:\\Program Files\\Other\\a.exe"),
                process("C:\\Program FilesSysmon"),
            ]),
            json!(["2", "3"]),
        ),
        case(
            "awscloudtrail",
            json!([{ "name": "x", "match": [{ "field": "ct.user", "ends_with": "-Deploy" }] }]),
            &json!([
                user("ci-deploy"),
                user("CI-DEPLOY"),
                user("deploy"),
                user("ci-deploy-2")
            ]),
            json!(["2", "3"]),
        ),
    ];
    let wrong = evaluate(&cases);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// What the reference evaluator says is wrong with some cases.
fn evaluate(cases: &[Value]) -> Vec<String> {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut child = Command::new("python3")
        .arg("-I")
        .arg(crates.join("opentide-lower/tests/common/run_cases.py"))
        .arg(crates.join("testdata/conformance/specifications-mir/scripts/mir_reference.py"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap();
    let input = serde_json::to_vec(cases).unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let out = child.wait_with_output().unwrap();
    let mut lines: Vec<String> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect();
    let ran = format!("ran {}", cases.len());
    assert_eq!(lines.pop(), Some(ran), "the evaluator stopped early");
    lines
}
