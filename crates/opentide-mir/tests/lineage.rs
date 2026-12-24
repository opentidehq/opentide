//! The three readings of lineage: the proof says that what is given is what
//! the formal definition has, and these that the definition has what a reader
//! of the specification would say.

#![expect(
    clippy::unwrap_used,
    reason = "a fixture that does not load fails the test"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use opentide_mir::{Asked, Checked, Read, decides, lineage, read, reads};
use serde_json::{Value, json};

/// Each valid fixture's name and its module.
fn fixtures() -> BTreeMap<String, Checked> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-mir/valid");
    fs::read_dir(dir)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let fixture: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
            let name = path.file_stem().unwrap().to_str().unwrap().to_owned();
            (name, module(&fixture["module"]))
        })
        .collect()
}

fn module(of: &Value) -> Checked {
    match read(&of.to_string()) {
        Ok(module) => module,
        Err(problems) => panic!("{}", problems[0].says),
    }
}

/// A module of some plans, with an alert level or none.
fn made(plans: &Value, alert: &Value) -> Checked {
    module(
        &json!({"mir": "1.0", "language": "test", "profile": "test/1",
        "plans": plans, "alert": alert}),
    )
}

fn columns(of: &Asked) -> String {
    let mut names = of.names.clone();
    names.sort();
    let names = names.join(" ");
    let row = if of.whole { ", the whole row" } else { "" };
    match (of.but, names.is_empty()) {
        (true, true) => format!("every column{row}"),
        (true, false) => format!("every column but {names}{row}"),
        (false, true) => format!("no column{row}"),
        (false, false) => format!("{names}{row}"),
    }
}

fn told(of: Option<&Vec<Read>>) -> String {
    let Some(of) = of else {
        return "something outside".to_owned();
    };
    let mut all: Vec<String> = of
        .iter()
        .map(|one| format!("{}: {}", one.names.join("|"), columns(&one.columns)))
        .collect();
    all.sort();
    all.join("; ")
}

#[test]
fn what_every_fixture_reads() {
    let mut out = String::new();
    for (name, module) in fixtures() {
        writeln!(out, "{name}").unwrap();
        writeln!(out, "  reads {}", told(reads(&module).as_ref())).unwrap();
        writeln!(out, "  decides {}", told(decides(&module).as_ref())).unwrap();
    }
    insta::assert_snapshot!(out);
}

fn source(name: &str) -> Value {
    json!({"node": "source", "name": name})
}

fn is(field: &str, value: &str) -> Value {
    json!({"test": {"field": field}, "op": "eq", "values": [{"const": value}], "missing": false})
}

#[test]
fn a_filter_reads_what_it_tests_and_a_map_what_each_of_its_terms_does() {
    let of = made(
        &json!({"main": {"node": "map",
            "input": {"node": "filter", "input": source("s"), "where": is("user", "root")},
            "set": [["who", {"field": "name"}], ["other", {"field": "nick"}]],
            "keep": ["who", "host"]}}),
        &json!(null),
    );
    assert_eq!(told(lineage(&of, "who").as_ref()), "s: name nick user");
    assert_eq!(
        told(lineage(&of, "host").as_ref()),
        "s: host name nick user"
    );
    assert_eq!(told(lineage(&of, "other").as_ref()), "s: name nick user");
    assert_eq!(told(decides(&of).as_ref()), "s: name nick user");
}

#[test]
fn a_source_that_only_an_unused_plan_names_is_listed_with_no_column() {
    let of = made(
        &json!({"main": source("s"), "spare": {"node": "filter", "input": source("t"),
            "where": is("a", "b")}}),
        &json!(null),
    );
    assert_eq!(told(decides(&of).as_ref()), "s: no column; t: no column");
}

#[test]
fn two_refs_to_a_plan_ask_it_for_what_both_do() {
    let side = |field: &str| json!({"node": "filter", "input": {"node": "ref", "plan": "all"}, "where": is(field, "x")});
    let of = made(
        &json!({"main": {"node": "union", "inputs": [side("a"), side("b")]}, "all": source("s")}),
        &json!(null),
    );
    assert_eq!(told(decides(&of).as_ref()), "s: a b");
}

#[test]
fn a_plan_that_many_name_is_gone_through_once() {
    let mut plans = serde_json::Map::new();
    for i in 0..40 {
        let name = if i == 0 {
            "main".to_owned()
        } else {
            format!("p{i}")
        };
        let next = json!({"node": "filter", "input": {"node": "ref", "plan": format!("p{}", i + 1)},
            "where": is(&format!("f{i}"), "x")});
        plans.insert(
            name,
            json!({"node": "union", "inputs": [next.clone(), next]}),
        );
    }
    plans.insert("p40".to_owned(), source("s"));
    let of = made(&Value::Object(plans), &json!(null));
    let all = decides(&of).unwrap();
    assert_eq!(all.len(), 1);
    assert_eq!(all[0].columns.names.len(), 40);
}
