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

use opentide_compile::exclusions::{Target, Written, named, read, written_with};
use opentide_compile::json::Json;
use opentide_core::stitched::{Piece, Stitched, Whose};
use opentide_lower::exclusions::Named;
use opentide_lower::session::Lowered;
use opentide_schema::platforms::PlatformId;
use serde_json::{Value, json};

const FILES: [(PlatformId, &str); 6] = [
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
];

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
        PlatformId::GoogleSecops => opentide_lower::yaral::lower(query),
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
    let mut entries = entries.clone();
    for entry in entries.as_array_mut().unwrap() {
        entry["reason"] = "r".into();
        entry["owner"] = "o".into();
    }
    let block = match platform {
        PlatformId::Exabeam => Json::object([("sequences", Json::Array(Vec::new()))]),
        PlatformId::GoogleSecops => Json::object([("condition", Json::str("$e"))]),
        PlatformId::Datadog => Json::object([(
            "cases",
            Json::Array(vec![Json::object([("condition", Json::str("a > 0"))])]),
        )]),
        _ => Json::object(Vec::<(String, Json)>::new()),
    };
    let mut own = read(Some(&Json::from(&entries)), platform).ok()?;
    let shared: Vec<_> = if last_is_shared {
        own.pop().into_iter().collect()
    } else {
        Vec::new()
    };
    let target = Target::of(platform, Some(&block), "r");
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
            for last_is_shared in [false, true] {
                // An entry of the file has a `match`, never a `raw`.
                let last = case["exclusions"].as_array().unwrap().last().unwrap();
                if last_is_shared && last.get("raw").is_some() {
                    continue;
                }
                let base = goldens["base"].as_str().unwrap();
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
                let engine = case.name == LOOKUP && members["from"] == "engine";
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

/// An entry that looks a value up in a context table. Nobody gave the table's key
/// column, a box that may fail the run, so its test stays in the query's filter.
const LOOKUP: &str = "exabeam/\"raw\"";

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

/// Without the exclusions the module is the one the author's query lowers to, with the
/// same places.
#[test]
fn the_rest_is_the_author_s_query() {
    for case in cases().into_iter().filter(|case| case.name != LOOKUP) {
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
        if platform == PlatformId::GoogleSecops {
            continue;
        }
        let document = opentide_schema::node::load(file).unwrap();
        let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
        let base = goldens["base"].as_str().unwrap();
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
        "module": value(&named.lowered),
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
