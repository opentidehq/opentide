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
    // An IPv4 network is also the IPv6 one it maps to, which Elasticsearch takes for the
    // same (#5712).
    assert_eq!(
        test_of(ECS, one("source.ip", "cidr", json!("10.0.0.0/8"))),
        json!({
            "test": { "field": "source.ip" }, "op": "cidr",
            "values": [{ "const": "10.0.0.0/8" }, { "const": "::ffff:a00:0/104" }],
            "missing": false,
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

// The trees that the proofs of what a query with its exclusions gives are about
// (`opentide-lower`, `excluded.rs` of each language). The parsers are not proved, so what
// those proofs take of a tree is held here on real compiled queries.

/// The platforms whose compiled queries are held to a shape.
const SHAPED: [PlatformId; 6] = [
    PlatformId::Graylog,
    PlatformId::CarbonBlackCloud,
    PlatformId::Datadog,
    PlatformId::SentinelOne,
    PlatformId::Exabeam,
    PlatformId::Harfanglab,
];

/// An Exabeam query whose lookup is negated by itself, after the `NOT` of the other
/// entries: `(Q) AND NOT (E) AND NOT (L)`. It ends in two `NOT`s, not one.
const TWO_NEGATIONS: &str = "exabeam/\"raw-context-table-beside-another\"";

/// Carbon Black queries that are nothing but `NOT`: it reads those only by themselves, so
/// within `(Q) AND NOT (E)` they are a box, and the proof's condition on `Q` fails.
const ONLY_DENIALS: [&str; 2] = [
    "carbon_black_cloud/NOT process_name:cmd.exe with 1",
    "carbon_black_cloud/NOT process_name:cmd.exe with 2",
];

/// Carbon Black exclusions that are nothing but `NOT` together, as a `raw` can be: `E` is
/// then read only by itself, and the proof's condition on it fails.
const DENYING_ENTRIES: [&str; 3] = [
    "carbon_black_cloud/process_name:a without NOT process_name:b",
    "carbon_black_cloud/process_name:a without -process_name:b",
    "carbon_black_cloud/process_name:a without NOT process_name:b AND NOT process_name:c",
];

/// Graylog queries of nothing but a text without a word, which may be no clause: the
/// proof's condition on `Q` fails.
const WORDLESS: [&str; 2] = ["graylog/\"-\" with 1", "graylog/\"-\" with 2"];

/// A tree as text, without the places of its parts.
fn placeless(tree: &impl std::fmt::Debug) -> String {
    let text = format!("{tree:?}");
    let mut parts = text.split("ByteSpan {");
    let mut made = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let (_, rest) = part.split_once('}').unwrap_or_default();
        made.push('_');
        made.push_str(rest);
    }
    made
}

/// What stands between the last parentheses of `compiled`, which is the author's query in
/// parentheses, then `negation`, then that and a `)`.
fn negated<'q>(at: &str, base: &str, negation: &str, compiled: &'q str) -> &'q str {
    let before = format!("({}{negation}", base.trim());
    compiled
        .strip_prefix(&before)
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or_else(|| panic!("{at}\nnot {before:?}, the exclusions and \")\""))
}

/// The text of each entry in the compiled query.
fn entry_texts(written: &Written) -> Vec<&str> {
    (0..written.entries.len())
        .map(|entry| {
            let own = || {
                let of = |piece: &&Piece| piece.of == Whose::Entry(entry);
                written.pieces.iter().filter(of)
            };
            let start = own().map(|piece| piece.start).min().unwrap();
            let end = own().map(|piece| piece.end).max().unwrap();
            written.query.get(start..end).unwrap()
        })
        .collect()
}

/// `theorem_any_describes`: the exclusions together are `any` of each, so what they are any
/// of is what each entry by itself is any of, one after the other. `any` gives the parts of
/// a tree that is an `any`.
fn any_of_the_entries<T: std::fmt::Debug>(
    at: &str,
    entries: &T,
    written: &Written,
    tree: impl Fn(&str) -> T,
    any: impl Fn(&T) -> Option<Vec<T>>,
) {
    fn parts<T: std::fmt::Debug>(
        of: &T,
        any: &impl Fn(&T) -> Option<Vec<T>>,
        into: &mut Vec<String>,
    ) {
        match any(of) {
            Some(all) => all.iter().for_each(|one| parts(one, any, into)),
            None => into.push(placeless(of)),
        }
    }
    let mut together = Vec::new();
    parts(entries, &any, &mut together);
    let mut each = Vec::new();
    for text in entry_texts(written) {
        parts(&tree(text), &any, &mut each);
    }
    assert!(each.len() >= written.entries.len(), "{at}");
    assert_eq!(together, each, "{at}");
}

/// Whether a part of a Lucene query surely is a clause: a text without an ASCII letter or
/// digit may have no word.
fn sure_clause(part: &opentide_lucene::reading::Part) -> bool {
    use opentide_lucene::reading::{Query, Says};
    match &part.says {
        Says::List { of, .. } => of.iter().any(|clause| sure_clause(&clause.part)),
        Says::Asks(_, Query::Text { text, .. }) => text.chars().any(|c| c.is_ascii_alphanumeric()),
        Says::Asks(..) => true,
    }
}

/// Whether two Lucene trees differ in the places of their parts alone.
fn same_says(one: &opentide_lucene::reading::Part, other: &opentide_lucene::reading::Part) -> bool {
    use opentide_lucene::reading::Says;
    match (&one.says, &other.says) {
        (
            Says::List { of, mixed },
            Says::List {
                of: others,
                mixed: other_mixed,
            },
        ) => {
            mixed == other_mixed
                && of.len() == others.len()
                && of.iter().zip(others).all(|(clause, other)| {
                    clause.role == other.role && same_says(&clause.part, &other.part)
                })
        }
        (Says::Asks(..), _) => one.says == other.says,
        _ => false,
    }
}

/// The fields a Lucene tree names.
fn fields(part: &opentide_lucene::reading::Part, into: &mut std::collections::BTreeSet<String>) {
    use opentide_lucene::reading::Says;
    match &part.says {
        Says::List { of, .. } => of.iter().for_each(|clause| fields(&clause.part, into)),
        Says::Asks(name, _) => into.extend(name.iter().map(|name| name.text.clone())),
    }
}

/// `lucene::excluded`: `excludes`, `stands_within` of `Q`, no `only_denies` of `E`, and a
/// list that is not `crowded`. The names in [`ONLY_DENIALS`], [`DENYING_ENTRIES`] and
/// [`WORDLESS`] are those that fail a condition.
fn lucene_shape(platform: PlatformId, name: &str, base: &str, written: &Written) {
    let compiled = written.query.as_str();
    use opentide_lucene::Dialect;
    use opentide_lucene::reading::{Part, Role, Says, read};
    let at = format!("{name}\n{compiled}");
    let dialect = Dialect::for_platform(platform.as_str());
    let tree = |query: &str| -> Part {
        read(query, dialect)
            .unwrap_or_else(|unread| panic!("{at}\n{query}: {}", unread.says))
            .unwrap_or_else(|| panic!("{at}\n{query}: no clause"))
    };
    let whole = tree(compiled);
    let query = tree(base);
    let entries = tree(negated(&at, base, ") AND NOT (", compiled));
    let Says::List { of, mixed: false } = &whole.says else {
        panic!("{at}\nnot a list that is not mixed: {:?}", whole.says);
    };
    let roles: Vec<Role> = of.iter().map(|clause| clause.role).collect();
    assert_eq!(roles, [Role::Must, Role::Not], "{at}");
    assert!(
        same_says(&of[0].part, &query),
        "{at}\nQ: {:?}\n{query:?}",
        of[0].part
    );
    assert!(
        same_says(&of[1].part, &entries),
        "{at}\nE: {:?}\n{entries:?}",
        of[1].part
    );
    any_of_the_entries(&at, &entries, written, tree, |part| match &part.says {
        Says::List { of, mixed: false } if of.iter().all(|one| one.role == Role::Should) => {
            Some(of.iter().map(|one| one.part.clone()).collect())
        }
        _ => None,
    });
    let only_denies = |part: &Part| {
        dialect == Dialect::CarbonBlack
            && matches!(&part.says, Says::List { of, .. } if of.iter().all(|c| c.role == Role::Not))
    };
    assert_eq!(sure_clause(&query), !WORDLESS.contains(&name), "{at}");
    assert_eq!(only_denies(&query), ONLY_DENIALS.contains(&name), "{at}");
    assert_eq!(
        only_denies(&entries),
        DENYING_ENTRIES.contains(&name),
        "{at}"
    );
    // More than eight fields could make the list crowded.
    let mut named = std::collections::BTreeSet::new();
    fields(&whole, &mut named);
    assert!(named.len() <= 8, "{at}\n{named:?}");
}

/// `datadog::excluded`'s `excludes`: the parts of `Q`, and then `NOT (E)`.
fn datadog_shape(name: &str, base: &str, written: &Written) {
    let compiled = written.query.as_str();
    use opentide_datadog::reading::{Part, Says, read};
    let at = format!("{name}\n{compiled}");
    let tree = |query: &str| -> Part {
        read(query)
            .unwrap_or_else(|(_, says)| panic!("{at}\n{query}: {says}"))
            .unwrap_or_else(|| panic!("{at}\n{query}: no clause"))
    };
    let whole = tree(compiled);
    let entries = tree(negated(&at, base, ") -(", compiled));
    let query = tree(base);
    let query = match &query.says {
        Says::And(parts) => parts.clone(),
        _ => vec![query],
    };
    let Says::And(parts) = &whole.says else {
        panic!("{at}\nnot an AND: {:?}", whole.says);
    };
    let (last, front) = parts
        .split_last()
        .unwrap_or_else(|| panic!("{at}\nno part"));
    let Says::Not(denied) = &last.says else {
        panic!("{at}\nthe last part is not a NOT: {last:?}");
    };
    assert_eq!(placeless(&front), placeless(&query), "{at}");
    assert_eq!(placeless(&**denied), placeless(&entries), "{at}");
    any_of_the_entries(&at, &entries, written, tree, |part| match &part.says {
        Says::Or(parts) => Some(parts.clone()),
        _ => None,
    });
}

/// `s1ql::excluded`'s `excludes`: the parts of `Q`, then the `NOT` of `E`.
fn s1ql_shape(name: &str, base: &str, written: &Written) {
    let compiled = written.query.as_str();
    use opentide_parse::ast::AstNode;
    use opentide_s1ql::ast;
    use opentide_s1ql::reading::{Part, Says, read};
    let at = format!("{name}\n{compiled}");
    let tree = |query: &str| -> Part {
        let (root, error) = opentide_s1ql::tree(query, false);
        assert!(error.is_none(), "{at}\n{query}: {error:?}");
        let filter = ast::Query::cast(root).and_then(|query| query.expr());
        read(&filter.unwrap_or_else(|| panic!("{at}\n{query}: no filter")))
    };
    let whole = tree(compiled);
    let entries = tree(negated(&at, base, "\n) AND !(", compiled));
    let query = tree(base);
    let query = match &query.says {
        Says::All(parts) => parts.clone(),
        _ => vec![query],
    };
    let Says::All(parts) = &whole.says else {
        panic!("{at}\nnot an AND: {:?}", whole.says);
    };
    let (last, front) = parts
        .split_last()
        .unwrap_or_else(|| panic!("{at}\nno part"));
    let Says::Not(denied) = &last.says else {
        panic!("{at}\nthe last part is not a NOT: {last:?}");
    };
    assert_eq!(placeless(&front), placeless(&query), "{at}");
    assert_eq!(placeless(&**denied), placeless(&entries), "{at}");
    any_of_the_entries(&at, &entries, written, tree, |part| match &part.says {
        Says::Any(parts) => Some(parts.clone()),
        _ => None,
    });
}

/// The tree of an Exabeam query that is one filter, as its lowering finds it.
fn exabeam_tree(at: &str, query: &str) -> opentide_exabeam::reading::Part {
    use opentide_exabeam::ast::{self, Part, Query};
    use opentide_parse::ast::AstNode;
    let file = opentide_exabeam::syntax_tree(query).and_then(ast::SourceFile::cast);
    let file = file.unwrap_or_else(|| panic!("{at}\n{query}: does not parse"));
    let mut queries = file.queries();
    let filter = match (file.filter(), queries.next(), queries.next()) {
        (filter, None, _) => filter,
        (None, Some(Query::Statement(statement)), None) => {
            let mut parts = statement.parts();
            match (parts.next(), parts.next()) {
                (Some(Part::Filter(filter)), None) => Some(filter),
                _ => None,
            }
        }
        _ => None,
    };
    let expr = filter.and_then(|filter| filter.expr());
    let expr = expr.unwrap_or_else(|| panic!("{at}\n{query}: not one filter"));
    opentide_exabeam::reading::part(expr)
}

/// Whether an Exabeam tree looks in a context table.
fn looks_in_a_table(part: &opentide_exabeam::reading::Part) -> bool {
    use opentide_exabeam::reading::Says;
    match &part.says {
        Says::Or(parts) => parts.iter().any(looks_in_a_table),
        Says::And(links) => links.iter().any(|link| looks_in_a_table(&link.part)),
        Says::Not(part) => looks_in_a_table(part),
        Says::In(..) => true,
        _ => false,
    }
}

/// `exabeam::excluded`: `excludes`, `joined_through`, and nothing that `looks_in` a table
/// but in [`LOOKUPS`].
fn exabeam_shape(name: &str, base: &str, written: &Written) {
    let compiled = written.query.as_str();
    use opentide_exabeam::reading::{Link, Part, Says};
    let at = format!("{name}\n{compiled}");
    let whole = exabeam_tree(&at, compiled);
    let query = exabeam_tree(&at, base);
    // A chain in parentheses is part of the list only where `AND` stands between all of
    // its terms: any other is one part.
    let query: Vec<Part> = match query.says {
        Says::And(links) if links.iter().skip(1).all(|link| link.joined) => {
            links.into_iter().map(|link| link.part).collect()
        }
        _ => vec![query],
    };
    let Says::And(links) = &whole.says else {
        panic!("{at}\nnot an AND: {:?}", whole.says);
    };
    let free = |link: &Link| link.bare && matches!(link.part.says, Says::Free(_));
    let unjoined = links
        .windows(2)
        .any(|pair| !(pair[1].joined || free(&pair[0]) && free(&pair[1])));
    assert!(!unjoined, "{at}\nterms side by side: {links:?}");
    assert_eq!(looks_in_a_table(&whole), LOOKUPS.contains(&name), "{at}");
    let parts: Vec<&Part> = links.iter().map(|link| &link.part).collect();
    let negations = if name == TWO_NEGATIONS { 2 } else { 1 };
    assert_eq!(parts.len(), query.len() + negations, "{at}\n{parts:?}");
    let (front, last) = parts.split_at(query.len());
    assert_eq!(
        placeless(&front),
        placeless(&query.iter().collect::<Vec<_>>()),
        "{at}"
    );
    let denied: Vec<&Part> = last
        .iter()
        .map(|part| match &part.says {
            Says::Not(denied) => &**denied,
            _ => panic!("{at}\nnot a NOT: {part:?}"),
        })
        .collect();
    if name != TWO_NEGATIONS {
        let entries = exabeam_tree(&at, negated(&at, base, ") AND NOT (", compiled));
        assert_eq!(placeless(&denied[0]), placeless(&&entries), "{at}");
        let tree = |entry: &str| exabeam_tree(&at, entry);
        any_of_the_entries(&at, &entries, written, tree, |part| match &part.says {
            Says::Or(parts) => Some(parts.clone()),
            _ => None,
        });
    }
}

/// HarfangLab: one condition, `(C) and not 1 of opentide_exclusion_*`, `C` the author's,
/// and the searches that the pattern reaches are the exclusions', one each.
fn harfanglab_shape(name: &str, base: &str, written: &Written) {
    use opentide_sigma::rule::{Detection, Expr, Search, What, read};
    const PREFIX: &str = "opentide_exclusion_";
    let compiled = &written.query;
    let at = format!("{name}\n{compiled}");
    let detection = |document: &str| -> (Detection, Expr) {
        let file = read(document, opentide_sigma::Dialect::HarfangLab)
            .unwrap_or_else(|(_, says)| panic!("{at}\n{document}: {says}"));
        assert_eq!(file.replaced, [], "{at}");
        let [one] = file.documents.as_slice() else {
            panic!("{at}\nnot one document");
        };
        let What::Detection(detection) = one.what.clone() else {
            panic!("{at}\nno detection rule");
        };
        let [condition] = detection.conditions.of.as_slice() else {
            panic!("{at}\nnot one condition");
        };
        assert_eq!(condition.aggregation, None, "{at}");
        let expr = condition.expr.clone();
        (detection, expr)
    };
    let (found, whole) = detection(compiled);
    let (author, query) = detection(base);
    let query = match &query {
        Expr::And(_, parts) => parts.clone(),
        _ => vec![query],
    };
    let Expr::And(_, parts) = &whole else {
        panic!("{at}\nnot an and: {whole:?}");
    };
    let (last, front) = parts
        .split_last()
        .unwrap_or_else(|| panic!("{at}\nno part"));
    let pattern = format!("{PREFIX}*");
    assert!(
        matches!(last, Expr::Not(_, of) if matches!(&**of, Expr::Selector {
            every: false, pattern: Some(found), ..
        } if *found == pattern)),
        "{at}\nthe last part is not `not 1 of {pattern}`: {last:?}"
    );
    assert_eq!(placeless(&front), placeless(&query), "{at}");
    let (added, own): (Vec<&Search>, Vec<&Search>) = found
        .searches
        .iter()
        .partition(|search| search.name.text.starts_with(PREFIX));
    let mut added: Vec<&str> = added
        .iter()
        .map(|search| search.name.text.as_str())
        .collect();
    added.sort_unstable();
    let mut expected: Vec<String> = written
        .entries
        .iter()
        .map(|(_, entry)| format!("{PREFIX}{}", entry.replace('-', "_")))
        .collect();
    expected.sort_unstable();
    assert_eq!(added, expected, "{at}");
    let searches: Vec<&Search> = author.searches.iter().collect();
    assert_eq!(placeless(&own), placeless(&searches), "{at}");
}

/// What the proofs take of the modules: the query's and the compiled query's are as drafted
/// with every pattern read, and naming the exclusions kept the rows but in [`LOOKUPS`].
fn premises(platform: PlatformId, name: &str, base: &str, written: &Written) {
    let compiled = lower(platform, &written.query);
    for lowered in [&lower(platform, base), &compiled] {
        assert!(lowered.as_drafted, "{name}");
        assert_eq!(lowered.unread, [""; 0], "{name}");
    }
    let named = named(compiled, written).unwrap();
    assert_eq!(named.same_rows, !LOOKUPS.contains(&name), "{name}");
}

/// Holds one compiled query to the shape of its language.
fn shape(platform: PlatformId, name: &str, base: &str, written: &Written) {
    premises(platform, name, base, written);
    match platform {
        PlatformId::Graylog | PlatformId::CarbonBlackCloud => {
            lucene_shape(platform, name, base, written);
        }
        PlatformId::Datadog => datadog_shape(name, base, written),
        PlatformId::SentinelOne => s1ql_shape(name, base, written),
        PlatformId::Exabeam => exabeam_shape(name, base, written),
        PlatformId::Harfanglab => harfanglab_shape(name, base, written),
        other => panic!("{name}: no shape for {}", other.as_str()),
    }
}

/// Every golden of these languages compiles to the tree that its proof is about.
#[test]
fn a_compiled_query_has_the_proved_shape() {
    let mut seen = Vec::new();
    for case in cases() {
        if SHAPED.contains(&case.platform) {
            shape(case.platform, &case.name, &case.base, &case.written);
            seen.push(case.name);
        }
    }
    for named in LOOKUPS.into_iter().chain([TWO_NEGATIONS]) {
        assert!(seen.iter().any(|name| name == named), "no case {named}");
    }
}

/// Author's queries that the goldens lack, by language, and two exclusions for them: among
/// them a chain of `AND`, an `OR` and one that starts with `NOT`.
fn authored() -> [(PlatformId, Vec<Value>, [Value; 2]); 6] {
    let entry = |name: &str, field: &str, value: Value| json!({ "name": name, "match": [{ "field": field, "is": value }] });
    let detection = |condition: &str| {
        json!({
            "a": { "Image|endswith": "\\cmd.exe" },
            "b": { "CommandLine|contains": "whoami" },
            "condition": condition,
        })
    };
    [
        (
            PlatformId::Graylog,
            vec![
                json!("source:a AND process_name:b AND destination_port:1"),
                json!("source:a OR process_name:b"),
                json!("\"-\""),
                json!("NOT process_name:cmd.exe"),
                json!("NOT process_name:cmd.exe AND source:a"),
            ],
            [
                entry("x", "source", json!("BUILD-01")),
                entry("y", "destination_port", json!(443)),
            ],
        ),
        (
            PlatformId::CarbonBlackCloud,
            vec![
                json!("process_name:a AND netconn_count:1 AND netconn_port:2"),
                json!("process_name:a OR netconn_count:1"),
                json!("NOT process_name:cmd.exe"),
                json!("NOT process_name:cmd.exe AND netconn_count:1"),
            ],
            [
                entry("x", "netconn_port", json!(443)),
                entry("y", "netconn_count", json!(0)),
            ],
        ),
        (
            PlatformId::Datadog,
            vec![
                json!("source:a AND @k:b AND @p:1"),
                json!("source:a OR @k:b"),
                json!("NOT source:a"),
                json!("-source:a @k:b"),
            ],
            [entry("x", "@p", json!(443)), entry("y", "@q", json!(80))],
        ),
        (
            PlatformId::SentinelOne,
            vec![
                json!("a.b = 'x' AND c.d = 'y' AND e.f = 'z'"),
                json!("a.b = 'x' OR c.d = 'y'"),
                json!("not a.b = 'x'"),
                json!("!(a.b = 'x') AND c.d = 'y'"),
            ],
            [
                entry("x", "src.process.name", json!("a.exe")),
                entry("y", "dst.port.number", json!(443)),
            ],
        ),
        (
            PlatformId::Exabeam,
            vec![
                json!("src_host:\"a\" AND user:\"b\" AND dest_host:\"c\""),
                json!("src_host:\"a\" OR user:\"b\""),
                json!("NOT user:\"b\""),
                json!("NOT user:\"b\" AND src_host:\"a\""),
                // Terms side by side, which stay one part of the compiled query's chain.
                json!("src_host:\"a\" user:\"b\""),
                json!("\"abc\" \"def\""),
                json!("src_host:\"a\" AND user:\"b\" user:\"c\""),
            ],
            [
                entry("x", "src_host", json!("BUILD-01")),
                entry("y", "dest_port", json!(443)),
            ],
        ),
        (
            PlatformId::Harfanglab,
            vec![
                detection("a and b"),
                detection("a or b"),
                detection("not a and b"),
                detection("not (a or b)"),
                detection("1 of them"),
            ],
            [
                entry("x", "AgentHostname", json!("BUILD-01")),
                entry("y", "DestinationPort", json!(443)),
            ],
        ),
    ]
}

/// [`authored`]'s queries, each with one exclusion and with two, and Carbon Black exclusions
/// that are nothing but `NOT`.
#[test]
fn an_authors_query_keeps_the_proved_shape() {
    for (platform, queries, entries) in authored() {
        for query in queries {
            let base = base_text(platform, &query);
            // The query, or the condition of HarfangLab's detection.
            let shown = query.get("condition").unwrap_or(&query);
            let shown = shown.as_str().unwrap_or_default();
            for count in 1..=entries.len() {
                let name = format!("{}/{shown} with {count}", platform.as_str());
                let entries = Value::Array(entries[..count].to_vec());
                let written = written(platform, &base, &entries, false);
                let written = written.unwrap_or_else(|| panic!("{name}: does not compile"));
                assert_eq!(written.entries.len(), count, "{name}");
                shape(platform, &name, &base, &written);
            }
        }
    }
    for name in DENYING_ENTRIES {
        let (query, raw) = name.split_once(" without ").unwrap_or_default();
        let base = query.trim_start_matches("carbon_black_cloud/");
        let entries = json!([{ "name": "x", "raw": raw }]);
        let platform = PlatformId::CarbonBlackCloud;
        let written = written(platform, base, &entries, false);
        let written = written.unwrap_or_else(|| panic!("{name}: does not compile"));
        shape(platform, name, base, &written);
    }
}
