//! Position on the fixtures of the specification: the proof says that what is
//! given is what the formal definition has, and these that the definition has
//! what the specification's reference script gives.

#![expect(
    clippy::unwrap_used,
    reason = "a fixture that does not load fails the test"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use opentide_mir::{Checked, MOST_POSITIONS, Part, Plan, all_parts, position, read};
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
            let Ok(module) = read(&fixture["module"].to_string()) else {
                panic!("{name} is not read");
            };
            (name, module)
        })
        .collect()
}

/// Every position of the filters and the steps of a module.
fn positions(module: &Checked) -> Vec<String> {
    let mut all = Vec::new();
    for (name, plan) in &module.module().plans {
        for found in all_parts(Part::Plan(plan)) {
            let kind = match found.part {
                Part::Plan(Plan::Filter { .. }) => "filter",
                Part::Step(_) => "step",
                _ => continue,
            };
            for roles in position(module, name, &found.way).unwrap() {
                let roles: Vec<String> = roles
                    .iter()
                    .map(|role| format!("{role:?}").to_lowercase())
                    .collect();
                all.push(format!("{name} {kind} [{}]", roles.join(" ")));
            }
        }
    }
    all.sort();
    all
}

#[test]
fn positions_of_every_filter_and_step() {
    let mut told = String::new();
    for (name, module) in fixtures() {
        for position in positions(&module) {
            writeln!(told, "{name}: {position}").unwrap();
        }
    }
    insta::assert_snapshot!(told);
}

/// A module of so many plans, each the union of two of the next one, the
/// second of them as `twin` has it.
fn twice(plans: usize, twin: impl Fn(Value) -> Value) -> Checked {
    let name = |i: usize| match i {
        0 => "main".to_owned(),
        _ => format!("p{i}"),
    };
    let mut all = serde_json::Map::new();
    for i in 0..plans {
        let next = json!({"node": "ref", "plan": name(i + 1)});
        let both = json!({"node": "union", "inputs": [next.clone(), twin(next)]});
        all.insert(name(i), both);
    }
    all.insert(
        name(plans),
        json!({"node": "filter", "input": {"node": "source", "name": "s"}, "where": {"lit": true}}),
    );
    let module =
        json!({"mir": "1.0", "language": "test", "profile": "test/1", "plans": all, "alert": null});
    match read(&module.to_string()) {
        Ok(module) => module,
        Err(problems) => panic!("{}", problems[0].says),
    }
}

/// A plan on the right of a left join.
fn optional(plan: Value) -> Value {
    json!({"node": "join", "kind": "left", "left": {"node": "source", "name": "l"}, "right": plan,
        "on": [[{"field": "u"}, {"field": "u"}]], "missing_key": "alone"})
}

#[test]
fn a_position_is_given_once_however_many_ways_have_it() {
    let module = twice(40, |plan| plan);
    let all = position(&module, "p40", &[]).unwrap();
    assert_eq!(all.len(), 1);
    assert_eq!(all[0].len(), 40);
}

#[test]
fn positions_are_all_given_or_too_many() {
    let module = twice(5, optional);
    assert_eq!(position(&module, "p5", &[]).unwrap().len(), 32);
    // 2 to the 12th is as many as are followed, and the plans before have as
    // many again.
    let module = twice(MOST_POSITIONS.ilog2() as usize, optional);
    assert!(position(&module, "main", &[]).is_err());
}

#[test]
fn a_place_that_is_not_there_has_no_position() {
    let module = twice(1, |plan| plan);
    assert!(position(&module, "other", &[]).unwrap().is_empty());
    assert!(position(&module, "main", &[7]).unwrap().is_empty());
}
