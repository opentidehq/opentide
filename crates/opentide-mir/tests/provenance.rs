//! Provenance: the proof says that what is given is what the formal
//! definition has, and these that the definition has what the specification
//! says of each node.

#![expect(
    clippy::unwrap_used,
    reason = "a fixture that does not load fails the test"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use opentide_mir::{Checked, Origin, Part, Plan, all_parts, provenance, read};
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

/// The names of the sources behind the rows of `main`, one plan of a module.
fn behind(main: &Value) -> Vec<String> {
    let of = module(
        &json!({"mir": "1.0", "language": "test", "profile": "test/1",
        "plans": {"main": main}, "alert": null}),
    );
    let mut all: Vec<String> = provenance(&of, "main", &[])
        .iter()
        .map(|origin| name_of(&of, origin))
        .collect();
    all.sort();
    all
}

/// What a source reads.
fn name_of(of: &Checked, origin: &Origin) -> String {
    let (_, plan) = of
        .module()
        .plans
        .iter()
        .find(|(name, _)| *name == origin.plan)
        .unwrap();
    let found = all_parts(Part::Plan(plan))
        .into_iter()
        .find(|found| found.way == origin.way)
        .unwrap();
    match found.part {
        Part::Plan(Plan::Source { names, .. }) => names.join("|"),
        Part::Plan(Plan::Alerts { rule, .. }) => format!("alerts:{rule}"),
        _ => panic!("a source is no other node"),
    }
}

#[test]
fn sources_behind_the_plans_of_every_fixture() {
    let mut told = String::new();
    for (name, module) in fixtures() {
        for (plan, _) in &module.module().plans {
            let mut all: Vec<String> = provenance(&module, plan, &[])
                .iter()
                .map(|origin| {
                    format!(
                        "{} at {}{:?}",
                        name_of(&module, origin),
                        origin.plan,
                        origin.way
                    )
                })
                .collect();
            all.sort();
            writeln!(told, "{name} {plan}: {}", all.join(", ")).unwrap();
        }
    }
    insta::assert_snapshot!(told);
}

fn source(name: &str) -> Value {
    json!({"node": "source", "name": name})
}

fn join(kind: &str) -> Value {
    json!({"node": "join", "kind": kind, "left": source("l"), "right": source("r"),
        "on": [[{"field": "u"}, {"field": "u"}]], "missing_key": "alone"})
}

#[test]
fn a_semi_or_anti_row_has_only_the_events_of_its_left_row() {
    assert_eq!(behind(&join("left")), ["l", "r"]);
    assert_eq!(behind(&join("semi")), ["l"]);
    assert_eq!(behind(&join("anti")), ["l"]);
}

#[test]
fn a_place_that_is_not_there_has_no_source() {
    let of = module(
        &json!({"mir": "1.0", "language": "test", "profile": "test/1",
        "plans": {"main": source("s")}, "alert": null}),
    );
    assert_eq!(provenance(&of, "main", &[]).len(), 1);
    assert!(provenance(&of, "other", &[]).is_empty());
    assert!(provenance(&of, "main", &[7]).is_empty());
}

#[test]
fn a_plan_that_many_name_is_looked_at_once() {
    let mut plans = serde_json::Map::new();
    for i in 0..40 {
        let name = if i == 0 {
            "main".to_owned()
        } else {
            format!("p{i}")
        };
        let next = json!({"node": "ref", "plan": format!("p{}", i + 1)});
        plans.insert(
            name,
            json!({"node": "union", "inputs": [next.clone(), next]}),
        );
    }
    plans.insert("p40".to_owned(), source("s"));
    let of = module(
        &json!({"mir": "1.0", "language": "test", "profile": "test/1",
        "plans": plans, "alert": null}),
    );
    let all = provenance(&of, "main", &[]);
    assert_eq!(all.len(), 1);
    assert_eq!(all[0].plan, "p40");
}
