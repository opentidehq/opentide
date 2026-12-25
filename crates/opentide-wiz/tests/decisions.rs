//! The proved decisions on the spec's examples and on the specifications' reference cases,
//! which cross-check the contracts themselves.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use opentide_wiz::exclusion::{self, Condition, Entry, Refusal};
use opentide_wiz::filter::Code;
use opentide_wiz::marker::Marker;
use opentide_wiz::staging::{Decision, MAX_PAGES, Node, decide};
use opentide_wiz::time::is_rfc3339;
use opentide_wiz::{Json, Problem, check_filters, exclusion_json};

fn json(text: &str) -> Json {
    serde_json::from_str(text).unwrap()
}

fn found(text: &str) -> Vec<(&'static str, String)> {
    check_filters(&json(text))
        .into_iter()
        .map(|p| (p.code.as_str(), p.path))
        .collect()
}

// ---- The catalogue ----

#[test]
fn the_catalogue_is_the_specifications_fixture() {
    // The SHA-256 of opentidehq/specifications' fixtures/platforms/wiz/catalogue.json.
    // The generator of opentidehq/opentide#5172 replaces the copy, and this pin with it.
    let copy = include_bytes!("../data/catalogue.json");
    assert_eq!(
        opentide_core::text::sha256_hex(copy),
        "6ec2a22037bff7045103a8516f7a8762135d45696a5c5b221f057cfc9fbe213d"
    );
    let loaded = opentide_wiz::catalog::cached();
    assert_eq!(loaded.provider, "wizsec/wiz 1.28.19776");
    let file = json(std::str::from_utf8(copy).unwrap());
    let count = |name: &str| file.get(name).and_then(Json::as_object).unwrap().len();
    assert_eq!((count("keys"), count("kinds")), (373, 66));
    assert_eq!(loaded.catalogue.enums.len(), count("enums"));
    let kinds = loaded
        .catalogue
        .groups
        .iter()
        .filter(|g| g.operators)
        .count();
    assert_eq!(kinds, 66);
}

#[test]
fn the_origin_table_is_the_specifications_fixture() {
    // The SHA-256 of opentidehq/specifications' fixtures/platforms/wiz/raw-records.json.
    let copy = include_bytes!("../data/raw-records.json");
    assert_eq!(
        opentide_core::text::sha256_hex(copy),
        "4d908d33b8117a2e43c0fe6ec7346bdc96f07de25d40132078e3f1a2354e3916"
    );
    let file = json(std::str::from_utf8(copy).unwrap());
    let texts = |record: &Json, name: &str| {
        record
            .get(name)
            .and_then(Json::as_array)
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().as_bytes().to_vec())
            .collect::<Vec<_>>()
    };
    let records = file.get("records").and_then(Json::as_array).unwrap();
    let compiled = &opentide_wiz::catalog::cached().catalogue.records;
    assert_eq!(records.len(), compiled.len());
    for (record, built) in records.iter().zip(compiled) {
        assert_eq!(texts(record, "origins"), built.origins);
        assert_eq!(texts(record, "fields"), built.fields);
    }
}

/// One valid value of `shape`, as the catalogue writes shapes.
fn sample(file: &Json, shape: &Json) -> String {
    match shape.as_str() {
        Some("string" | "interface {}") => "\"x\"".to_owned(),
        Some("bool") => "true".to_owned(),
        Some("number" | "int") => "1".to_owned(),
        Some("datetime") => "\"2026-12-25T00:00:00Z\"".to_owned(),
        Some(other) => panic!("unknown shape {other}"),
        None => {
            let pair = shape.as_array().unwrap();
            match pair[0].as_str().unwrap() {
                "list" => format!("[{}]", sample(file, &pair[1])),
                "enum" => file
                    .get("enums")
                    .and_then(|e| e.get(pair[1].as_str().unwrap()))
                    .and_then(Json::as_array)
                    .map_or_else(
                        || "\"x\"".to_owned(),
                        |v| format!("{:?}", v[0].as_str().unwrap()),
                    ),
                "object" => {
                    let kind = pair[1].as_str().unwrap();
                    let ops = file.get("kinds").and_then(|k| k.get(kind)).unwrap();
                    let (op, value) = ops.as_object().unwrap().iter().next().unwrap();
                    format!("{{{op:?}: {}}}", sample(file, value))
                }
                other => panic!("unknown shape {other}"),
            }
        }
    }
}

/// `value` under the dotted `key`.
fn nest(key: &str, value: &str) -> String {
    key.rsplit('.').fold(value.to_owned(), |inner, name| {
        format!("{{{name:?}: {inner}}}")
    })
}

#[test]
fn every_key_and_operator_of_the_catalogue_is_accepted_and_a_planted_mistake_is_not() {
    let file = json(include_str!("../data/catalogue.json"));
    let errors = |text: &str| {
        check_filters(&json(text))
            .into_iter()
            .filter(|p| !p.code.is_warning())
            .map(|p| p.code)
            .collect::<Vec<_>>()
    };
    let keys = file.get("keys").and_then(Json::as_object).unwrap();
    for (key, shape) in keys {
        let good = nest(key, &sample(&file, shape));
        assert_eq!(errors(&good), [], "{good}");
        // An unknown key beside it, a wrong value, an emptied leaf.
        let unknown = nest(&format!("{key}Zz"), "true");
        assert_eq!(errors(&unknown), [Code::FilterKey], "{unknown}");
        let null = nest(key, "null");
        assert!(!errors(&null).is_empty(), "{null}");
        let Some(kind) = shape.as_array().filter(|a| a[0].as_str() == Some("object")) else {
            continue;
        };
        assert_eq!(errors(&nest(key, "{}")), [Code::Filter], "{key}");
        let ops = file
            .get("kinds")
            .and_then(|k| k.get(kind[1].as_str().unwrap()))
            .and_then(Json::as_object)
            .unwrap();
        for (op, value) in ops {
            let good = nest(key, &format!("{{{op:?}: {}}}", sample(&file, value)));
            assert_eq!(errors(&good), [], "{good}");
            let bad = nest(key, &format!("{{{op:?}: null}}"));
            assert_eq!(errors(&bad).len(), 1, "{bad}");
        }
        let bad = nest(key, "{\"noSuchOperator\": true}");
        assert_eq!(errors(&bad), [Code::FilterOperator], "{bad}");
    }
}

// ---- V4 ----

#[test]
fn the_specifications_invalid_filters_raise_their_codes_at_their_paths() {
    let cases = [
        (r#"{}"#, "wiz_filter", ""),
        (r#"[]"#, "wiz_filter", ""),
        (r#"{"or": []}"#, "wiz_filter", ".or"),
        (r#"{"and": [{}]}"#, "wiz_filter", ".and.0"),
        (r#"{"actor": {}}"#, "wiz_filter", ".actor"),
        (
            r#"{"actor": {"mfa": {"equals": false}}}"#,
            "wiz_filter_key",
            ".actor.mfa",
        ),
        (
            r#"{"actor": {"and": [{"MFA": {"equals": false}}]}}"#,
            "wiz_filter_key",
            ".actor.and",
        ),
        (
            r#"{"actor.MFA": {"equals": false}}"#,
            "wiz_filter_key",
            ".actor.MFA",
        ),
        (
            r#"{"actor": {"IPCIDR": {"isSet": false}}}"#,
            "wiz_filter_operator",
            ".actor.IPCIDR.isSet",
        ),
        (
            r#"{"actor": {"IPCIDR": {"isInRange": []}}}"#,
            "wiz_filter_value",
            ".actor.IPCIDR.isInRange",
        ),
        (
            r#"{"actor": {"IPCIDR": {"isInRange": [1]}}}"#,
            "wiz_filter_value",
            ".actor.IPCIDR.isInRange.0",
        ),
        (
            r#"{"origin": {"equals": ["NOPE"]}}"#,
            "wiz_filter_value",
            ".origin.equals.0",
        ),
        (
            r#"{"actor": {"MFA": {"equals": "false"}}}"#,
            "wiz_filter_value",
            ".actor.MFA.equals",
        ),
    ];
    for (text, code, path) in cases {
        assert_eq!(found(text), [(code, path.to_owned())], "{text}");
    }
}

#[test]
fn every_finding_is_its_own_in_the_order_of_the_text() {
    assert_eq!(
        found(r#"{"nope": 1, "or": [{"actor": {"MFA": {"equals": 1}}}, {}]}"#),
        [
            ("wiz_filter_key", ".nope".to_owned()),
            ("wiz_filter_value", ".or.0.actor.MFA.equals".to_owned()),
            ("wiz_filter", ".or.1".to_owned()),
        ]
    );
}

#[test]
fn an_unknown_key_names_the_nearest() {
    let problems = check_filters(&json(r#"{"actor": {"mfa": {"equals": false}}}"#));
    assert_eq!(
        problems,
        [Problem {
            code: Code::FilterKey,
            path: ".actor.mfa".to_owned(),
            nearest: Some("MFA".to_owned()),
            at: None,
        }]
    );
}

#[test]
fn an_open_enum_takes_any_string_with_a_warning() {
    let loaded = opentide_wiz::catalog::cached();
    let file = json(include_str!("../data/catalogue.json"));
    assert!(loaded.catalogue.enums.iter().any(Option::is_none));
    let keys = file.get("keys").and_then(Json::as_object).unwrap();
    let kinds = file.get("kinds").unwrap();
    let open = |name: &str| file.get("enums").and_then(|e| e.get(name)) == Some(&Json::Null);
    let (key, op) = keys
        .iter()
        .find_map(|(key, shape)| {
            let kind = shape.as_array()?.get(1)?.as_str()?;
            let ops = kinds.get(kind)?.as_object()?;
            let (op, _) = ops.iter().find(|(_, v)| {
                v.as_array().is_some_and(|l| {
                    l[0].as_str() == Some("list")
                        && l[1].as_array().is_some_and(|e| {
                            e[0].as_str() == Some("enum") && open(e[1].as_str().unwrap())
                        })
                })
            })?;
            Some((key.clone(), op.clone()))
        })
        .expect("a key with an open enum");
    let text = nest(&key, &format!("{{{op:?}: [\"ANYTHING\"]}}"));
    let problems = check_filters(&json(&text));
    assert_eq!(problems.len(), 1, "{text}");
    assert_eq!(problems[0].code.as_str(), "wiz_filter_value_open");
    assert!(problems[0].code.is_warning());
    let text = nest(&key, &format!("{{{op:?}: [7]}}"));
    assert_eq!(check_filters(&json(&text))[0].code, Code::FilterValue);
}

#[test]
fn a_filter_nested_past_the_depth_is_refused_not_overflowed() {
    let mut filter = json(r#"{"actor": {"MFA": {"equals": false}}}"#);
    for _ in 0..10_000 {
        filter = Json::Object([("and".to_owned(), Json::Array(vec![filter]))].into());
    }
    let problems = check_filters(&filter);
    assert_eq!(problems.len(), 1);
    assert_eq!(problems[0].code, Code::Filter);
    // Its drop is recursive; leak it rather than recurse in the test.
    std::mem::forget(filter);
}

#[test]
fn times_are_rfc_3339() {
    for good in [
        "2026-12-25T10:00:00Z",
        "2024-02-29T23:59:60.5+02:00",
        "2000-02-29T00:00:00-23:59",
    ] {
        assert!(is_rfc3339(good.as_bytes()), "{good}");
    }
    for bad in [
        "",
        "2026-12-25",
        "2026-12-25 10:00:00Z",
        "2026-12-25t10:00:00z",
        "2026-12-25T10:00:00",
        "2026-13-01T00:00:00Z",
        "2026-02-29T00:00:00Z",
        "1900-02-29T00:00:00Z",
        "2026-04-31T00:00:00Z",
        "2026-12-25T24:00:00Z",
        "2026-12-25T10:00:00.Z",
        "2026-12-25T10:00:00+2:00",
        "2026-12-25T10:00:00Z ",
    ] {
        assert!(!is_rfc3339(bad.as_bytes()), "{bad}");
    }
}

// ---- V1 ----

const UUID: &str = "00000000-0000-4000-8003-000000000380";
const LINE: &str = "opentide: 00000000-0000-4000-8003-000000000380";

#[test]
fn the_marker_is_the_last_line_only() {
    let marker = Marker::new(UUID).unwrap();
    for (text, want) in [
        (format!("text\n\n{LINE}"), true),
        (format!("text\r\n{LINE}  \r\n\n"), true),
        (LINE.to_owned(), true),
        (format!("{LINE}\nmore"), false),
        (format!("text {LINE}"), false),
        (format!("  {LINE}"), false),
        (LINE.to_uppercase(), false),
        (format!("{LINE}0"), false),
        (String::new(), false),
    ] {
        assert_eq!(marker.has_marker(&text), want, "{text:?}");
    }
}

#[test]
fn a_description_is_trimmed_and_ends_with_the_marker() {
    let marker = Marker::new(&UUID.to_uppercase()).unwrap();
    assert_eq!(marker.describe(" é rule \n\n"), format!("é rule\n\n{LINE}"));
    assert_eq!(marker.describe(" \u{3000}\n"), LINE);
    assert!(marker.has_marker(&marker.describe("x")));
}

#[test]
fn a_marker_takes_only_a_hyphenated_uuid() {
    for bad in [
        "",
        "x",
        "00000000000040008003000000000380",
        "0000000-00000-4000-8003-000000000380",
    ] {
        assert!(Marker::new(bad).is_none(), "{bad}");
    }
}

// ---- V2 ----

fn node(id: &str, description: &str, builtin: bool, deleted: bool) -> Node {
    Node {
        id: id.to_owned(),
        builtin,
        deleted,
        description: description.to_owned(),
    }
}

#[test]
fn the_staging_decision() {
    let marker = Marker::new(UUID).unwrap();
    let mine = |id: &str| node(id, &format!("x\n\n{LINE}"), false, false);
    let other = || node("b", "x", false, false);
    let run = |nodes: &[Node], pages: &[bool]| decide(nodes, pages, &marker);
    assert_eq!(run(&[other()], &[false]), Decision::Create);
    assert_eq!(
        run(&[other(), mine("a")], &[true, false]),
        Decision::Adopt(1)
    );
    assert_eq!(
        run(&[mine("a"), mine("c")], &[false]),
        Decision::Duplicated(vec![0, 1])
    );
    assert_eq!(run(&[mine("a")], &[true]), Decision::LookupFailed);
    assert_eq!(
        run(&[other(), mine("a")], &[false, false]),
        Decision::LookupFailed
    );
    assert_eq!(
        run(&[mine("a"), mine("a")], &[true, false]),
        Decision::LookupFailed
    );
    assert_eq!(run(&[], &[]), Decision::LookupFailed);
    let mut pages = vec![true; MAX_PAGES - 1];
    pages.push(false);
    assert_eq!(run(&[other()], &pages), Decision::Create);
    pages.insert(0, true);
    assert_eq!(run(&[other()], &pages), Decision::LookupFailed);
    assert_eq!(
        run(&[node("a", LINE, true, false)], &[false]),
        Decision::Create
    );
    assert_eq!(
        run(&[node("a", LINE, false, true)], &[false]),
        Decision::Create
    );
}

// ---- V3 ----

fn condition(field: &str, operator: &str, nets: &[&str]) -> Condition {
    Condition {
        field: field.to_owned(),
        operator: operator.to_owned(),
        values: nets.iter().map(|n| (*n).to_owned()).collect(),
    }
}

fn entry(nets: &[&str]) -> Entry {
    Entry {
        conditions: vec![condition("actor.IP", "cidr", nets)],
    }
}

fn written(has_filters: bool, entries: &[Entry]) -> Json {
    let filters = json(r#"{"actor": {"MFA": {"equals": false}}}"#);
    let out = exclusion::compile(false, has_filters, entries)
        .unwrap()
        .unwrap();
    exclusion_json(&out, &filters)
}

#[test]
fn an_entry_compiles_to_the_specs_guarded_or() {
    let out = written(true, &[entry(&["10.0.0.0/8"])]);
    assert_eq!(
        out,
        json(
            r#"{"and": [{"actor": {"MFA": {"equals": false}}},
                {"or": [{"actor": {"IP": {"isSet": false}}},
                        {"actor": {"IPCIDR": {"isNotInRange": ["10.0.0.0/8"]}}}]}]}"#
        )
    );
    assert_eq!(check_filters(&out), []);
    assert_eq!(
        check_filters(&written(false, &[entry(&["10.0.0.0/8", "::1/128"])])),
        []
    );
}

#[test]
fn the_conditions_of_one_entry_hold_together() {
    let both = Entry {
        conditions: vec![
            condition("actor.IP", "cidr", &["10.0.0.0/8"]),
            condition("actor.IP", "cidr", &["10.1.0.0/16"]),
        ],
    };
    let out = written(false, &[both]);
    let or = out.get("and").and_then(Json::as_array).unwrap()[0].get("or");
    assert_eq!(or.and_then(Json::as_array).unwrap().len(), 3);
}

#[test]
fn no_entry_leaves_the_rules_filter_alone() {
    assert_eq!(
        written(true, &[]),
        json(r#"{"actor": {"MFA": {"equals": false}}}"#)
    );
    assert!(exclusion::compile(false, false, &[]).unwrap().is_none());
    assert!(exclusion::compile(true, false, &[]).unwrap().is_none());
}

#[test]
fn what_cannot_be_compiled_is_refused() {
    let good = || entry(&["10.0.0.0/8"]);
    let refused = |entries: &[Entry]| exclusion::compile(false, true, entries).unwrap_err();
    for bad in [
        condition("actor.IP", "is", &["10.0.0.1"]),
        condition("actor.name", "cidr", &["10.0.0.0/8"]),
        condition("actor.ip", "cidr", &["10.0.0.0/8"]),
        condition("actor.IP", "cidr", &[]),
    ] {
        let entries = [
            good(),
            Entry {
                conditions: vec![bad],
            },
        ];
        assert_eq!(refused(&entries), Refusal::Operator(1));
    }
    assert_eq!(
        refused(&[Entry { conditions: vec![] }]),
        Refusal::Operator(0)
    );
    let runtime = exclusion::compile(true, false, &[good()]).unwrap_err();
    assert_eq!(runtime.code(), "exclusion_unsupported");
    assert_eq!(
        Refusal::Operator(0).code(),
        "exclusion_operator_unsupported"
    );
}
