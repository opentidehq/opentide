//! The compiled goldens of the exclusions spec (opentidehq/specifications,
//! `fixtures/exclusions/compiled/`, copied to `tests/fixtures/exclusions/`):
//! each case compiles to its text exactly, or is refused with its code. The
//! files are the spec's: change them by copying again, not by editing.

#![expect(
    clippy::unwrap_used,
    reason = "a golden file that does not read fails the test"
)]

use opentide_compile::exclusions::{
    Finding, RULE_SOURCE, Target, WORKSPACE_SOURCE, Written, compile_written, read, written_with,
};
use opentide_compile::json::Json;
use opentide_core::stitched::{Place, Whose, place};
use opentide_schema::objects::platform::harfanglab::document::sigma;
use opentide_schema::platforms::PlatformId;

const SENTINEL: &str = include_str!("fixtures/exclusions/sentinel.yaml");
const DEFENDER: &str = include_str!("fixtures/exclusions/microsoft_defender.yaml");
const SPLUNK: &str = include_str!("fixtures/exclusions/splunk.yaml");
const GRAYLOG: &str = include_str!("fixtures/exclusions/graylog.yaml");
const CARBON_BLACK: &str = include_str!("fixtures/exclusions/carbon_black_cloud.yaml");
const DATADOG: &str = include_str!("fixtures/exclusions/datadog.yaml");
const ELASTIC: &str = include_str!("fixtures/exclusions/elastic.yaml");
const GOOGLE_SECOPS: &str = include_str!("fixtures/exclusions/google_secops.yaml");
const SYSDIG: &str = include_str!("fixtures/exclusions/sysdig.yaml");

const CROWDSTRIKE: &str = include_str!("fixtures/exclusions/crowdstrike.yaml");
const SENTINEL_ONE: &str = include_str!("fixtures/exclusions/sentinel_one.yaml");
const HARFANGLAB: &str = include_str!("fixtures/exclusions/harfanglab.yaml");
const EXABEAM: &str = include_str!("fixtures/exclusions/exabeam.yaml");

fn text<'a>(value: &'a serde_json::Value, key: &str) -> Option<&'a str> {
    value.get(key).and_then(serde_json::Value::as_str)
}

/// A block of `platform`, of Elastic's type `kind`, whose form takes every
/// entry: the goldens are about the text an entry compiles to.
fn every(platform: PlatformId, kind: Option<&str>) -> Target {
    let block = match (platform, kind) {
        (_, Some(kind)) => Json::object([("type", Json::str(kind))]),
        (PlatformId::GoogleSecops, None) => Json::object([("condition", Json::str("$e"))]),
        (PlatformId::Datadog, None) => Json::object([(
            "cases",
            Json::Array(vec![Json::object([("condition", Json::str("a > 0"))])]),
        )]),
        (PlatformId::Exabeam, None) => Json::object([("sequences", Json::Array(Vec::new()))]),
        _ => Json::object(Vec::<(String, Json)>::new()),
    };
    Target::of(platform, Some(&block), "r")
}

/// The cases that differ from their golden, of `cases` in all.
fn mismatches(file: &str, platform: PlatformId, cases: usize) -> Vec<String> {
    let document = opentide_schema::node::load(file).unwrap();
    let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    assert_eq!(text(&goldens, "platform"), Some(platform.as_str()));
    let base = text(&goldens, "base").unwrap();
    let written = goldens["cases"].as_array().unwrap();
    assert_eq!(written.len(), cases, "{}", platform.as_str());
    written
        .iter()
        .filter_map(|case| {
            let base = text(case, "base").unwrap_or(base);
            let found = compiled(case, platform, base, &every(platform, None));
            let expected = match (text(case, "compiled"), text(case, "refused")) {
                (Some(compiled), None) => Ok(compiled.to_owned()),
                (None, Some(code)) => Err(vec![code.to_owned()]),
                _ => panic!("a case has `compiled` or `refused`: {case}"),
            };
            (found != expected).then(|| mismatch(platform, case, &expected, &found))
        })
        .collect()
}

fn mismatch<T: std::fmt::Debug>(
    platform: PlatformId,
    case: &serde_json::Value,
    expected: &T,
    found: &T,
) -> String {
    format!(
        "{}/{}:\n  expected {expected:?}\n  found    {found:?}",
        platform.as_str(),
        case["name"]
    )
}

/// What `case` compiles to on `base`, or the codes that refuse it.
fn compiled(
    case: &serde_json::Value,
    platform: PlatformId,
    base: &str,
    target: &Target,
) -> Result<String, Vec<String>> {
    let mut entries = case["exclusions"].clone();
    // A golden lists its entries in composition order, which is name order.
    let names: Vec<&str> = entries
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["name"].as_str().unwrap())
        .collect();
    assert!(names.is_sorted(), "{}: {names:?}", platform.as_str());
    // A golden entry holds what compiles: every entry also has these.
    for entry in entries.as_array_mut().unwrap() {
        entry["reason"] = "r".into();
        entry["owner"] = "o".into();
    }
    let entries = Json::from(&entries);
    let date = jiff::civil::date(2026, 12, 23);
    // A golden names the code once; the compiler reports each entry.
    compile_written(base, Some(&entries), target, "contoso", date).map_err(
        |findings: Vec<Finding>| {
            let mut codes: Vec<String> = findings
                .iter()
                .map(|finding| finding.code.to_owned())
                .collect();
            codes.dedup();
            codes
        },
    )
}

/// Sysdig's goldens are the rule's `exceptions`: the block's own, then one for
/// each entry. `part` is the rule's event source, or `tuning` for a tuning of
/// a rule whose source the block does not say; `snapshot` is then the source
/// the tenant's snapshot gives the rule.
#[test]
fn sysdig_goldens() {
    let document = opentide_schema::node::load(SYSDIG).unwrap();
    let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    assert_eq!(text(&goldens, "platform"), Some("sysdig"));
    let cases = goldens["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 56);
    let sysdig = PlatformId::Sysdig;
    let found: Vec<String> = cases
        .iter()
        .filter_map(|case| {
            let base = case.get("base").unwrap_or(&goldens["base"]);
            let mut block = serde_json::json!({ "exceptions": base });
            match text(case, "part") {
                None => {}
                Some("tuning") => block["append_to_rule"] = "A rule Falco does not ship".into(),
                Some(source) => block["source"] = source.into(),
            }
            let sources = text(case, "snapshot").map(|source| {
                let rule = ("A rule Falco does not ship".to_owned(), source.to_owned());
                ("contoso".to_owned(), [rule].into())
            });
            let target = Target::of(sysdig, Some(&Json::from(&block)), "r")
                .with_rule_sources(&sources.into_iter().collect());
            let found = compiled(case, sysdig, "", &target).map(|exceptions| {
                let mut all = base.as_array().unwrap().clone();
                all.extend(serde_json::from_str::<Vec<serde_json::Value>>(&exceptions).unwrap());
                serde_json::Value::Array(all)
            });
            let expected = match text(case, "refused") {
                Some(code) => Err(vec![code.to_owned()]),
                None => Ok(case["compiled"].clone()),
            };
            (found != expected).then(|| mismatch(sysdig, case, &expected, &found))
        })
        .collect();
    assert!(found.is_empty(), "{}", found.join("\n"));
}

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

/// HarfangLab's goldens are the `detection` of the Sigma document a deploy
/// sends. `part` is `yara` for a YARA file, which takes none.
#[test]
fn harfanglab_goldens() {
    let document = opentide_schema::node::load(HARFANGLAB).unwrap();
    let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    assert_eq!(text(&goldens, "platform"), Some("harfanglab"));
    let cases = goldens["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 22);
    let harfanglab = PlatformId::Harfanglab;
    let found: Vec<String> = cases
        .iter()
        .filter_map(|case| {
            let block = match text(case, "part") {
                Some("yara") => serde_json::json!({ "yara": { "condition": "a" } }),
                _ => serde_json::json!({ "sigma": {} }),
            };
            let target = Target::of(harfanglab, Some(&Json::from(&block)), "r");
            let base = case.get("base").filter(|base| base.is_object());
            let base = sigma_document(base.unwrap_or(&goldens["base"]));
            let found = compiled(case, harfanglab, &base, &target).map(|document| {
                let document = opentide_schema::node::load(&document).unwrap();
                let detection = document.root_node().unwrap().get("detection").unwrap();
                serde_json::to_value(Json::from_node(detection)).unwrap()
            });
            let expected = match text(case, "refused") {
                Some(code) => Err(vec![code.to_owned()]),
                None => Ok(case["compiled"].clone()),
            };
            (found != expected).then(|| mismatch(harfanglab, case, &expected, &found))
        })
        .collect();
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// Elastic's goldens are by the part of the body an entry goes into: the
/// `filters` of a rule (no `part`), an `esql` rule's query, or none
/// (`machine_learning`).
#[test]
fn elastic_goldens() {
    let document = opentide_schema::node::load(ELASTIC).unwrap();
    let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    assert_eq!(text(&goldens, "platform"), Some("elastic"));
    let cases = goldens["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 32);
    let elastic = PlatformId::Elastic;
    let found: Vec<String> = cases
        .iter()
        .filter_map(|case| {
            let refused = text(case, "refused").map(|code| vec![code.to_owned()]);
            let (base, target) = match text(case, "part") {
                None => ("", every(elastic, Some("query"))),
                Some("esql") => (text(case, "base").unwrap(), every(elastic, Some("esql"))),
                Some(kind) => ("", every(elastic, Some(kind))),
            };
            let found = compiled(case, elastic, base, &target);
            let expected = match refused {
                Some(codes) => Err(codes),
                None if target.is_filters() => {
                    // The deployed `filters`: the base's, then the one filter.
                    let mut filters = case["base"].as_array().unwrap().clone();
                    filters.push(case["compiled"].as_array().unwrap().last().unwrap().clone());
                    assert_eq!(filters, *case["compiled"].as_array().unwrap(), "{case}");
                    let found = found
                        .clone()
                        .map(|filter| serde_json::from_str::<serde_json::Value>(&filter).unwrap());
                    let filter = filters.pop().unwrap();
                    return (found.as_ref() != Ok(&filter))
                        .then(|| mismatch(elastic, case, &Ok(filter), &found));
                }
                None => Ok(text(case, "compiled").unwrap().to_owned()),
            };
            (found != expected).then(|| mismatch(elastic, case, &expected, &found))
        })
        .collect();
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn sentinel_goldens() {
    let found = mismatches(SENTINEL, PlatformId::Sentinel, 20);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn microsoft_defender_goldens() {
    let found = mismatches(DEFENDER, PlatformId::MicrosoftDefender, 5);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn splunk_goldens() {
    let found = mismatches(SPLUNK, PlatformId::Splunk, 16);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn graylog_goldens() {
    let found = mismatches(GRAYLOG, PlatformId::Graylog, 16);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn carbon_black_cloud_goldens() {
    let found = mismatches(CARBON_BLACK, PlatformId::CarbonBlackCloud, 17);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn datadog_goldens() {
    let found = mismatches(DATADOG, PlatformId::Datadog, 17);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn google_secops_goldens() {
    let found = mismatches(GOOGLE_SECOPS, PlatformId::GoogleSecops, 18);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn exabeam_goldens() {
    let found = mismatches(EXABEAM, PlatformId::Exabeam, 19);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn sentinel_one_goldens() {
    let found = mismatches(SENTINEL_ONE, PlatformId::SentinelOne, 20);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn crowdstrike_goldens() {
    let found = mismatches(CROWDSTRIKE, PlatformId::Crowdstrike, 19);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// Each compiled `events` section passes the YARA-L check (#4462).
#[test]
fn every_compiled_yaral_golden_passes_its_check() {
    let compiled = compiled_cases(GOOGLE_SECOPS);
    assert_eq!(compiled.len(), 14);
    for events in compiled {
        let rule = format!("rule r {{\nevents:\n{events}\ncondition:\n$e\n}}\n");
        let errors: Vec<String> =
            opentide_yaral::diagnostics(&rule, &opentide_yaral::Context::SECTIONS)
                .into_iter()
                .filter(|d| d.severity == opentide_core::Severity::Error)
                .map(|d| d.message)
                .collect();
        assert!(errors.is_empty(), "{events}: {errors:?}");
    }
}

/// Each compiled query passes its language's check (#4460, #4463).
#[test]
fn every_compiled_expression_golden_passes_its_check() {
    use opentide_lucene::Dialect;
    type Check = fn(&str) -> Vec<opentide_core::Diagnostic>;
    let checks: [(&str, Check); 6] = [
        (GRAYLOG, |query| {
            opentide_lucene::analyze_with(query, Dialect::Graylog).diagnostics
        }),
        (CARBON_BLACK, |query| {
            opentide_lucene::analyze_with(query, Dialect::CarbonBlack).diagnostics
        }),
        (DATADOG, |query| {
            opentide_datadog::analyze_with(query, &opentide_datadog::Context::RULE).diagnostics
        }),
        (CROWDSTRIKE, |query| {
            opentide_cql::analyze_with(query, &opentide_cql::Profile::CORRELATION_RULE).diagnostics
        }),
        (SENTINEL_ONE, |query| {
            opentide_s1ql::analyze_with(query, &opentide_s1ql::Context::SUB_QUERY).diagnostics
        }),
        (EXABEAM, |query| {
            opentide_exabeam::analyze_with(query, &opentide_exabeam::Context::RULE).diagnostics
        }),
    ];
    for (file, check) in checks {
        for compiled in compiled_cases(file) {
            let errors: Vec<String> = check(&compiled)
                .into_iter()
                .filter(|d| d.severity == opentide_core::Severity::Error)
                .map(|d| d.message)
                .collect();
            assert!(errors.is_empty(), "{compiled}: {errors:?}");
        }
    }
}

/// The `compiled` texts of a golden file.
fn compiled_cases(file: &str) -> Vec<String> {
    let document = opentide_schema::node::load(file).unwrap();
    let goldens = Json::from_node(document.root_node().unwrap());
    let Some(Json::Array(cases)) = goldens.get("cases") else {
        panic!("cases")
    };
    cases
        .iter()
        .filter_map(|case| case.get("compiled")?.as_str().map(str::to_owned))
        .collect()
}

/// Each compiled ES|QL query passes its check (#4461).
#[test]
fn every_compiled_esql_golden_passes_its_check() {
    let compiled = compiled_cases(ELASTIC);
    assert_eq!(compiled.len(), 14);
    for query in compiled {
        let errors: Vec<String> = opentide_esql::analyze(&query)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == opentide_core::Severity::Error)
            .map(|d| d.message)
            .collect();
        assert!(errors.is_empty(), "{query}: {errors:?}");
    }
}

/// Each compiled search passes the SPL check (#4459).
#[test]
fn every_compiled_splunk_golden_passes_the_spl_check() {
    let document = opentide_schema::node::load(SPLUNK).unwrap();
    let goldens = Json::from_node(document.root_node().unwrap());
    let Some(Json::Array(cases)) = goldens.get("cases") else {
        panic!("cases")
    };
    for compiled in cases
        .iter()
        .filter_map(|case| case.get("compiled")?.as_str())
    {
        let errors: Vec<String> = opentide_spl::analyze(compiled)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == opentide_core::Severity::Error)
            .map(|d| d.message)
            .collect();
        assert!(errors.is_empty(), "{compiled}: {errors:?}");
    }
}

/// Each golden's entries, all of the rule or the last one of the file, compiled
/// with whose each part of the query is.
fn written(
    platform: PlatformId,
    base: &str,
    target: &Target,
    case: &serde_json::Value,
    last_is_shared: bool,
) -> Option<Written> {
    let mut entries = case["exclusions"].clone();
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
    let date = jiff::civil::date(2026, 12, 23);
    written_with(base, &own, &shared, target, "contoso", date).ok()
}

/// The query's pieces are its own text, whole and in order, and each entry's
/// pieces are what it compiles to with no other entry beside it.
#[test]
fn a_compiled_query_says_whose_each_part_is() {
    let files = [
        (PlatformId::Sentinel, SENTINEL),
        (PlatformId::MicrosoftDefender, DEFENDER),
        (PlatformId::Splunk, SPLUNK),
        (PlatformId::Graylog, GRAYLOG),
        (PlatformId::CarbonBlackCloud, CARBON_BLACK),
        (PlatformId::Datadog, DATADOG),
        (PlatformId::GoogleSecops, GOOGLE_SECOPS),
        (PlatformId::Elastic, ELASTIC),
    ];
    for (platform, file) in files {
        let document = opentide_schema::node::load(file).unwrap();
        let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
        let mut seen = 0;
        for case in goldens["cases"].as_array().unwrap() {
            let name = format!("{}/{}", platform.as_str(), case["name"]);
            let (base, target) = match (platform, text(case, "part")) {
                (PlatformId::Elastic, None) => ("", every(platform, Some("query"))),
                (_, Some(kind)) => (
                    text(case, "base").unwrap_or_default(),
                    every(platform, Some(kind)),
                ),
                _ => (text(&goldens, "base").unwrap(), every(platform, None)),
            };
            // An entry of the file has a `match`, never a `raw`.
            let last = case["exclusions"].as_array().unwrap().last().unwrap();
            let homes: &[bool] = if last.get("raw").is_some() {
                &[false]
            } else {
                &[false, true]
            };
            for &last_is_shared in homes {
                let Some(all) = written(platform, base, &target, case, last_is_shared) else {
                    continue;
                };
                seen += 1;
                let names: Vec<&str> = case["exclusions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|entry| entry["name"].as_str().unwrap())
                    .collect();
                let home = |at: usize| {
                    if last_is_shared && at + 1 == names.len() {
                        WORKSPACE_SOURCE
                    } else {
                        RULE_SOURCE
                    }
                };
                let expected: Vec<(&str, String)> = names
                    .iter()
                    .enumerate()
                    .map(|(at, name)| (home(at), (*name).to_owned()))
                    .collect();
                assert_eq!(all.entries, expected, "{name}");
                let mut of_query = String::new();
                let mut has = vec![false; names.len()];
                for piece in &all.pieces {
                    let part = all.query.get(piece.start..piece.end).unwrap();
                    match piece.of {
                        Whose::Query(from) => {
                            assert_eq!(Some(part), base.get(from..from + part.len()), "{name}");
                            assert_eq!(
                                place(&all.pieces, piece.start, piece.end),
                                Place::Query(from, from + part.len()),
                                "{name}"
                            );
                            of_query.push_str(part);
                        }
                        Whose::Entry(at) => {
                            has[at] = true;
                            let mut alone = case.clone();
                            alone["exclusions"] =
                                serde_json::Value::Array(vec![case["exclusions"][at].clone()]);
                            let alone = written(platform, base, &target, &alone, false)
                                .unwrap_or_else(|| panic!("{name} alone: {part}"));
                            assert!(alone.query.contains(part), "{name}: {part}");
                        }
                    }
                }
                assert_eq!(of_query, base.trim(), "{name}");
                assert!(has.iter().all(|has| *has), "{name}: an entry adds nothing");
            }
        }
        assert!(seen > 8, "{}: {seen}", platform.as_str());
    }
}

/// With no entry that applies, the query is the author's, whole.
#[test]
fn a_query_with_no_exclusion_is_all_the_author_s() {
    let target = every(PlatformId::Sentinel, None);
    let date = jiff::civil::date(2026, 12, 23);
    let base = "  T | where a == 1  \n";
    let alone = written_with(base, &[], &[], &target, "contoso", date).unwrap();
    assert_eq!(alone, Written::alone(base));
    assert_eq!(alone.query, base);
    assert_eq!(
        place(&alone.pieces, 0, base.len()),
        Place::Query(0, base.len())
    );
}
