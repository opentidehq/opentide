//! What costs too much ends with what it lacks, and never with the stack or
//! the memory (specs/mir.md, "In full").
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    reason = "a module that does not load fails the test"
)]

use opentide_mir::{
    Environment, Event, Lacks, Picks, RaisedAlert, Row, Trace, Value, evaluate, read,
};
use serde_json::{Value as Json, json};

const MINUTE: i64 = 60_000_000_000;

/// Steps that a test spends in no time.
const FEW: u64 = 1_000_000;

fn module(plans: &Json) -> String {
    json!({"mir": "1.0", "language": "test", "profile": "test/1", "plans": plans, "alert": null})
        .to_string()
}

fn source() -> Json {
    json!({"node": "source", "name": "events"})
}

/// What puts a plan inside another.
type Around = Box<dyn Fn(Json) -> Json>;

/// This many events, a minute after each other, with these fields.
fn events(many: usize, fields: impl Fn(usize) -> Row) -> Trace {
    let events: Vec<Event> = (0..many)
        .map(|i| {
            let time = i64::try_from(i).unwrap() * MINUTE;
            Event {
                id: format!("e{i}"),
                source: "events".to_owned(),
                time,
                arrived: time,
                fields: fields(i),
            }
        })
        .collect();
    Trace {
        times: vec![i64::try_from(many).unwrap() * MINUTE],
        events,
    }
}

fn given(plans: &Json, trace: &Trace, budget: Option<u64>) -> Result<Vec<RaisedAlert>, Lacks> {
    let text = module(plans);
    let module = read(&text).unwrap_or_else(|why| panic!("{why:?} in {text:.400}"));
    let env = Environment {
        references: Vec::new(),
        boxes: Vec::new(),
        open: Vec::new(),
        pick: Some(Picks::First),
        exact: true,
        budget,
    };
    evaluate(&module, trace, &env)
}

/// Plans that each read the one before, `make` saying how.
fn chain(many: usize, make: impl Fn(Json) -> Json) -> Json {
    let mut plans = serde_json::Map::new();
    plans.insert("p0".to_owned(), source());
    for i in 1..many {
        let before = json!({"node": "ref", "plan": format!("p{}", i - 1)});
        plans.insert(format!("p{i}"), make(before));
    }
    let last = json!({"node": "ref", "plan": format!("p{}", many - 1)});
    plans.insert("main".to_owned(), last);
    Json::Object(plans)
}

fn filter(input: &Json) -> Json {
    json!({"node": "filter", "input": input, "where": {"lit": true}})
}

fn field(name: &str) -> Json {
    json!({"field": name})
}

fn by_time() -> Json {
    json!([{"by": field("$time"), "dir": "asc", "missing": "first"}])
}

fn sequence(steps: &Json, pick: &str) -> Json {
    json!({"node": "sequence", "steps": steps, "order": by_time(), "ties": "pick",
        "within": null, "missing_key": "drop", "pick": pick})
}

fn user(_: usize) -> Row {
    vec![("u".to_owned(), Value::Int(1))]
}

#[test]
fn a_long_chain_of_plans_lacks_depth() {
    let plans = chain(3_000, |before| filter(&before));
    assert!(matches!(
        given(&plans, &events(1, user), None),
        Err(Lacks::Depth)
    ));
}

#[test]
fn a_chain_that_rules_have_is_evaluated() {
    let plans = chain(60, |before| filter(&before));
    assert_eq!(
        given(&plans, &events(3, user), None).map_or(0, |alerts| alerts[0].rows.len()),
        3
    );
}

/// Whatever stands inside what: it ends before the stack does, in a build
/// without optimization too, where a call takes the most of it.
#[test]
fn whatever_nests_ends_before_the_stack() {
    let scalar = |of: Json| json!({"scalar": of, "column": "u"});
    let first = || json!([{"name": "a", "input": source(), "by": [], "times": 1}]);
    let kinds: Vec<(&str, Around)> = vec![
        (
            "map",
            Box::new(move |b| {
                json!({"node": "map", "input": source(), "keep": ["u"],
            "set": [["u", scalar(b)]]})
            }),
        ),
        (
            "join",
            Box::new(|b| {
                json!({"node": "join", "kind": "inner", "left": source(), "right": b,
            "on": [[field("u"), field("u")]], "missing_key": "drop"})
            }),
        ),
        (
            "apply",
            Box::new(|b| {
                json!({"node": "apply", "input": source(), "plan": b, "kind": "inner",
            "params": []})
            }),
        ),
        (
            "sequence",
            Box::new(move |b| {
                let mut steps = first();
                steps[0]["input"] = b;
                sequence(&steps, "every")
            }),
        ),
        (
            "group",
            Box::new(|b| {
                json!({"node": "group", "input": b, "keys": [["u", field("u")]],
            "missing_key": "drop", "aggs": [{"name": "n", "agg": "count"}]})
            }),
        ),
        (
            "window",
            Box::new(|b| {
                json!({"node": "window", "input": b, "partition": [], "order": [],
            "frame": "all", "aggs": [{"name": "n", "agg": "count"}]})
            }),
        ),
        (
            "scan",
            Box::new(|b| {
                json!({"node": "scan", "input": b, "partition": [], "order": by_time(),
            "state": [["n", {"const": 0}]], "steps": [], "emit": {"lit": true}})
            }),
        ),
        (
            "keep",
            Box::new(|b| json!({"node": "keep", "input": b, "n": 2, "order": by_time()})),
        ),
        (
            "path",
            Box::new(|b| {
                json!({"node": "path", "link": b, "from": field("u"),
            "to": field("u"), "min": 1, "max": 1, "as": ["u", "b", "n"]})
            }),
        ),
    ];
    for (name, make) in kinds {
        let got = given(&chain(1_000, make), &events(1, user), None);
        assert!(matches!(got, Err(Lacks::Depth)), "{name}");
    }
}

#[test]
fn plans_read_twice_each_lack_budget() {
    let twice = |before: Json| json!({"node": "union", "inputs": [before.clone(), before]});
    assert!(matches!(
        given(&chain(40, twice), &events(0, user), Some(FEW)),
        Err(Lacks::Budget)
    ));
}

#[test]
fn every_path_through_events_that_share_a_key_lacks_budget() {
    let path = json!({"node": "path", "link": source(), "from": field("u"), "to": field("u"),
        "min": 1, "max": null, "as": ["a", "b", "n"]});
    assert!(matches!(
        given(&json!({"main": path}), &events(30, user), Some(FEW)),
        Err(Lacks::Budget)
    ));
}

#[test]
fn windows_that_hop_by_a_millisecond_lack_budget() {
    let hop = json!({"node": "hop", "input": source(), "time": field("$time"), "size": "1h",
        "step": "1ms", "partial": "keep", "as": ["from", "to"]});
    assert!(matches!(
        given(&json!({"main": hop}), &events(1, user), Some(FEW)),
        Err(Lacks::Budget)
    ));
}

#[test]
fn a_grid_of_too_many_times_lacks_budget() {
    let time = |of: &str| json!({"const": of, "type": "time"});
    let fill = json!({"node": "fill", "input": source(), "keys": [], "on_empty": "row",
        "axis": "t", "from": time("1970-01-01T00:00:00Z"), "to": time("2100-01-01T00:00:00Z"),
        "step": "1ms", "set": []});
    assert!(matches!(
        given(&json!({"main": fill}), &events(1, user), Some(FEW)),
        Err(Lacks::Budget)
    ));
}

#[test]
fn a_step_that_stands_too_often_lacks_budget() {
    let steps = json!([{"name": "a", "input": source(), "by": [], "times": 1_099_511_627_776_u64}]);
    assert!(matches!(
        given(
            &json!({"main": sequence(&steps, "every")}),
            &events(1, user),
            Some(FEW)
        ),
        Err(Lacks::Budget)
    ));
}

#[test]
fn a_larger_budget_gives_what_a_smaller_one_lacks() {
    let plans = json!({"main": filter(&source())});
    let trace = events(100, user);
    assert!(matches!(
        given(&plans, &trace, Some(100)),
        Err(Lacks::Budget)
    ));
    assert_eq!(
        given(&plans, &trace, Some(1_000)).map_or(0, |alerts| alerts[0].rows.len()),
        100
    );
}
