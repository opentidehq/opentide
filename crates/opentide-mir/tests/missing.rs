//! Missing outcomes in place: the proof says that what is given is what the
//! formal definition has, and these that the definition has what the
//! specification says of each kind of predicate.

#![expect(
    clippy::unwrap_used,
    reason = "a fixture that does not load fails the test"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use opentide_mir::{Checked, InPlace, Part, Predicate, all_parts, missing_in_place, read};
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

/// The outcome of each test in a plan, first to last.
fn outcomes(of: &Checked, plan: &str) -> Vec<(Vec<usize>, Option<InPlace>)> {
    let (_, root) = of
        .module()
        .plans
        .iter()
        .find(|(name, _)| *name == plan)
        .unwrap();
    let mut all: Vec<_> = all_parts(Part::Plan(root))
        .into_iter()
        .filter(|found| matches!(found.part, Part::Predicate(Predicate::Test(_))))
        .map(|found| {
            let said = missing_in_place(of, plan, &found.way);
            (found.way, said)
        })
        .collect();
    all.sort_by(|a, b| a.0.cmp(&b.0));
    all
}

/// The outcome of each test of a filter that has this predicate.
fn kept(predicate: &Value) -> Vec<InPlace> {
    let of = module(
        &json!({"mir": "1.0", "language": "test", "profile": "test/1",
        "plans": {"main": {"node": "filter", "input": {"node": "source", "name": "s"},
            "where": predicate}}, "alert": null}),
    );
    outcomes(&of, "main")
        .into_iter()
        .map(|(_, said)| said.unwrap())
        .collect()
}

#[test]
fn outcomes_of_the_tests_of_every_fixture() {
    let mut told = String::new();
    for (name, module) in fixtures() {
        for (plan, _) in &module.module().plans {
            for (way, said) in outcomes(&module, plan) {
                let said = match said {
                    Some(said) => format!("{said:?}").to_lowercase(),
                    None => "of no filter".to_owned(),
                };
                writeln!(told, "{name} {plan}{way:?}: {said}").unwrap();
            }
        }
    }
    insta::assert_snapshot!(told);
}

use InPlace::{Depends, Goes, Stays};

/// A test of a field for a value.
fn is(field: &str, missing: impl Into<Value>) -> Value {
    json!({"test": {"field": field}, "op": "eq", "values": [{"const": "x"}], "missing": missing.into()})
}

#[test]
fn a_row_stays_only_where_the_test_is_true_of_nothing() {
    assert_eq!(kept(&is("a", true)), [Stays]);
    assert_eq!(kept(&is("a", false)), [Goes]);
    assert_eq!(kept(&is("a", "unknown")), [Goes]);
}

#[test]
fn a_conjunct_alone_says_what_happens_to_the_row() {
    // The other conjunct can still drop the row that this one keeps.
    let both = json!({"all": [is("a", false), is("b", true)]});
    assert_eq!(kept(&both), [Goes, Stays]);
}

#[test]
fn an_alternative_can_keep_what_a_test_does_not() {
    let either = json!({"any": [is("a", false), is("b", true)]});
    assert_eq!(kept(&either), [Depends, Stays]);
    // Below the outermost `all` the others count.
    let inner = json!({"any": [{"all": [is("a", true), is("b", false)]}, {"lit": false}]});
    assert_eq!(kept(&inner), [Depends, Goes]);
}

#[test]
fn a_negation_keeps_what_the_test_drops_but_not_the_unknown() {
    assert_eq!(kept(&json!({"not": is("a", false)})), [Stays]);
    assert_eq!(kept(&json!({"not": is("a", true)})), [Goes]);
    assert_eq!(kept(&json!({"not": is("a", "unknown")})), [Goes]);
    let settled = json!({"not": {"settle": is("a", "unknown")}});
    assert_eq!(kept(&settled), [Stays]);
}

#[test]
fn a_test_of_no_values_does_not_ask_what_is_missing() {
    let none = |all: bool, negated: bool| {
        let mut test = json!({"test": {"field": "a"}, "op": "eq", "values": [],
            "negated": negated, "missing": "unknown"});
        if all {
            test["match"] = json!("all");
        }
        kept(&test)
    };
    assert_eq!(none(false, false), [Goes]);
    assert_eq!(none(false, true), [Stays]);
    assert_eq!(none(true, false), [Stays]);
    assert_eq!(none(true, true), [Goes]);
}

#[test]
fn a_compared_value_can_be_missing_too() {
    let with = |both: Value| {
        kept(
            &json!({"test": {"field": "a"}, "op": "eq", "values": [{"field": "b"}],
            "missing": false, "both_missing": both}),
        )
    };
    assert_eq!(with(json!(true)), [Depends]);
    assert_eq!(with(json!(false)), [Goes]);
    // A constant is never missing.
    let mut constant = is("a", false);
    constant["both_missing"] = json!(true);
    assert_eq!(kept(&constant), [Goes]);
}

#[test]
fn an_open_outcome_may_be_any_of_its_candidates() {
    let open = |candidates: Value| {
        is(
            "a",
            json!({"open": candidates, "id": "o", "reason": "not documented"}),
        )
    };
    assert_eq!(kept(&open(json!([true, false]))), [Depends]);
    assert_eq!(kept(&open(json!([false, "unknown"]))), [Goes]);
    assert_eq!(kept(&open(json!("any"))), [Depends]);
}

#[test]
fn a_value_missing_in_one_element_leaves_the_others() {
    let over = |of: &str| {
        let mut p = json!({"as": "x", "where": {"test": {"element": "x"}, "op": "eq",
            "values": [{"const": "x"}], "missing": false}});
        p[of] = json!({"field": "l"});
        kept(&p)
    };
    assert_eq!(over("some"), [Depends]);
    assert_eq!(over("every"), [Goes]);
}

#[test]
fn a_place_of_no_test_of_a_filter_has_no_outcome() {
    let of = module(
        &json!({"mir": "1.0", "language": "test", "profile": "test/1",
        "plans": {"main": {"node": "filter", "input": {"node": "source", "name": "s"},
            "where": {"all": [is("a", true), {"lit": true}]}}}, "alert": null}),
    );
    let way = outcomes(&of, "main")[0].0.clone();
    assert_eq!(missing_in_place(&of, "main", &way), Some(Stays));
    assert_eq!(missing_in_place(&of, "other", &way), None);
    assert_eq!(missing_in_place(&of, "main", &[]), None);
    assert_eq!(missing_in_place(&of, "main", &way[..way.len() - 1]), None);
    let mut lit = way.clone();
    *lit.last_mut().unwrap() += 1;
    assert_eq!(missing_in_place(&of, "main", &lit), None);
}

/// Whether a written value counts as missing, by what a test does with a list.
/// A row stays where it does, as only then is the test true.
#[test]
fn a_written_list_is_missing_as_the_option_counts_it() {
    let said = |elements: &str, value: Value| {
        kept(
            &json!({"test": {"field": "a"}, "op": "eq", "values": [{"const": value}],
            "elements": elements, "missing": false, "both_missing": true}),
        )
    };
    assert_eq!(said("whole", json!([null, "x"])), [Goes]);
    assert_eq!(said("single", json!([])), [Goes]);
    assert_eq!(said("single", json!(["x", "y"])), [Stays]);
    for elements in ["any", "all"] {
        assert_eq!(said(elements, json!([])), [Goes]);
        assert_eq!(said(elements, json!([[null], "x"])), [Stays]);
    }
}
