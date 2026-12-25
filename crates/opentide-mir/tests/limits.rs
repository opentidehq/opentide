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

fn module(plans: &Json, alert: &Json) -> String {
    json!({"mir": "1.0", "language": "test", "profile": "test/1", "plans": plans, "alert": alert})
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
    raised(plans, &Json::Null, trace, budget)
}

fn raised(
    plans: &Json,
    alert: &Json,
    trace: &Trace,
    budget: Option<u64>,
) -> Result<Vec<RaisedAlert>, Lacks> {
    let text = module(plans, alert);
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
        given(&plans, &trace, Some(10_000)).map_or(0, |alerts| alerts[0].rows.len()),
        100
    );
}

fn call(name: &str, args: &Json) -> Json {
    json!({"call": name, "args": args})
}

/// One more column.
fn with(input: &Json, name: &str, of: &Json) -> Json {
    json!({"node": "map", "input": input, "set": [[name, of]]})
}

/// A state that each event makes anew, of which only the last is read.
fn state(start: &Json, next: &Json) -> Json {
    json!({"node": "scan", "input": source(), "partition": [], "order": by_time(),
        "state": [["n", start]], "steps": [{"when": {"lit": true}, "set": [["n", next]]}],
        "emit": {"lit": true}})
}

/// A row with a text of 50 KB.
fn long(i: usize) -> Row {
    let mut row = wide(i);
    row.push(("line".to_owned(), Value::Str("x".repeat(50_000))));
    row
}

fn wide(i: usize) -> Row {
    (0..30)
        .map(|k| (format!("c{k:02}"), Value::Str(format!("v{i}"))))
        .chain([("u".to_owned(), Value::Int(1))])
        .collect()
}

/// A value costs by its size: one that doubles is soon too large.
#[test]
fn values_that_double_lack_budget() {
    let n = || field("n");
    let mut text = call("concat", &json!([n(), n()]));
    text["missing"] = json!("spread");
    let mut longer = json!({"call": "replace", "args": [n(), {"const": "x"}, {"const": "xx"}]});
    longer["case"] = json!("exact");
    let list = call("list_concat", &json!([n(), n()]));
    for (name, start, next) in [
        ("concat", json!("x"), text),
        ("replace", json!("x"), longer),
        ("list_concat", json!([1]), list),
    ] {
        let plans = json!({"main": state(&json!({"const": start}), &next)});
        let got = given(&plans, &events(60, user), Some(FEW));
        assert!(matches!(got, Err(Lacks::Budget)), "{name}");
    }
}

/// What a number is written with is paid for before it is made.
#[test]
fn a_number_written_too_wide_lacks_budget() {
    for (of, option) in [(json!(5), "width"), (json!(2.5), "decimals")] {
        let mut wide = call("format_number", &json!([{"const": of}]));
        wide[option] = json!(4_000_000_000_u64);
        let plans = json!({"main": with(&source(), "a", &wide)});
        let got = given(&plans, &events(1, user), None);
        assert!(matches!(got, Err(Lacks::Budget)), "{option}");
    }
}

/// A list in a list in a list: comparing, writing and dropping one goes as deep
/// as it nests.
#[test]
fn a_value_that_nests_too_deep_lacks_depth() {
    let deeper = call("list", &json!([field("n"), {"const": 1}]));
    let plans = json!({"main": state(&json!({"const": 1}), &deeper)});
    assert!(given(&plans, &events(100, user), None).is_ok());
    assert!(matches!(
        given(&plans, &events(1_000, user), None),
        Err(Lacks::Depth)
    ));
}

/// Rows cost by their width, before a node makes many of one.
#[test]
fn many_wide_rows_lack_budget() {
    let hop = json!({"node": "hop", "input": source(), "time": field("$time"), "size": "1h",
        "step": "1s", "partial": "keep", "as": ["from", "to"]});
    let join = json!({"node": "join", "kind": "inner", "left": source(), "right": source(),
        "on": [[field("u"), field("u")]], "missing_key": "drop", "clash": "left"});
    let many: Vec<usize> = (0..2_000).collect();
    let expand = json!({"node": "expand", "input": with(&source(), "l", &json!({"const": many})),
        "columns": [["l", "x"]], "missing": "keep", "empty": "drop"});
    for (name, plan) in [("hop", hop), ("join", join), ("expand", expand)] {
        let got = given(&json!({"main": plan}), &events(150, long), Some(FEW));
        assert!(matches!(got, Err(Lacks::Budget)), "{name}");
    }
}

/// The alerts of all runs are held together.
#[test]
fn alerts_of_many_runs_lack_budget() {
    let alert = json!({"schedule": {"every": "1m", "lookback": "100h"}, "unit": "row"});
    let mut trace = events(100, long);
    let end = trace.times[0];
    trace.times = (0..300).map(|run| end + run * MINUTE).collect();
    assert!(matches!(
        raised(&json!({"main": source()}), &alert, &trace, Some(FEW)),
        Err(Lacks::Budget)
    ));
}

/// Comparing a long text with many others costs by its length.
#[test]
fn a_join_on_long_texts_lacks_budget() {
    let key = |i: usize| vec![("k".to_owned(), Value::Str(format!("{i:020000}")))];
    let join = json!({"node": "join", "kind": "inner", "left": source(), "right": source(),
        "on": [[field("k"), field("k")]], "missing_key": "drop", "clash": "left"});
    assert!(matches!(
        given(&json!({"main": join}), &events(100, key), Some(10_000)),
        Err(Lacks::Budget)
    ));
}

/// A row in the group of each combination of its lists' elements.
#[test]
fn keys_of_many_lists_lack_budget() {
    let lists = |_: usize| {
        let all = (0..100).map(Value::Int).collect();
        vec![("l".to_owned(), Value::List(all))]
    };
    let keys: Vec<Json> = (0..4)
        .map(|k| json!([format!("k{k}"), field("l")]))
        .collect();
    let group = json!({"node": "group", "input": source(), "keys": keys, "missing_key": "drop",
        "list_key": "each", "aggs": [{"name": "n", "agg": "count"}]});
    assert!(matches!(
        given(&json!({"main": group}), &events(1, lists), None),
        Err(Lacks::Budget)
    ));
}

/// What a node made and dropped is given back: wide rows through many plans are
/// what rules have.
#[test]
fn ordinary_rules_on_wide_rows_are_evaluated() {
    let mut plan = source();
    for k in 0..6 {
        plan = with(&plan, &format!("m{k}"), &field("line"));
    }
    let got = given(&json!({"main": plan}), &events(200, long), None);
    assert_eq!(got.map_or(0, |alerts| alerts[0].rows.len()), 200);
}

fn running(agg: &str) -> Json {
    json!({"node": "window", "input": source(), "partition": [], "order": by_time(),
        "frame": {"rows": [null, 0]},
        "aggs": [{"name": "d", "agg": agg, "of": field("k")}]})
}

/// This many characters of text.
fn text(long: usize) -> impl Fn(usize) -> Row {
    move |_| vec![("k".to_owned(), Value::Str("x".repeat(long)))]
}

/// What an aggregate read is given back with each row and each column, or a
/// window over some hundred texts would hold all it ever read.
#[test]
fn ordinary_aggregates_on_long_texts_are_evaluated() {
    let window = given(
        &json!({"main": running("max")}),
        &events(200, text(20_000)),
        None,
    );
    assert_eq!(window.map_or(0, |alerts| alerts[0].rows.len()), 200);

    let aggs: Vec<Json> = (0..20)
        .map(|k| json!({"name": format!("d{k}"), "agg": "any", "of": field("k")}))
        .collect();
    let group = json!({"node": "group", "input": source(), "keys": [], "aggs": aggs,
        "on_empty": "row"});
    let got = given(&json!({"main": group}), &events(200, text(50_000)), None);
    assert_eq!(got.map_or(0, |alerts| alerts[0].rows.len()), 1);
}

/// The state of a `scan` takes the place of the one before.
#[test]
fn a_scan_that_carries_a_long_list_is_evaluated() {
    let names: Vec<String> = (0..500).map(|i| format!("{i:01000}")).collect();
    let mut scan = state(&json!({"const": names}), &field("n"));
    scan["emit"] = json!({"lit": false});
    let got = given(&json!({"main": scan}), &events(700, user), None);
    assert_eq!(got.map_or(9, |alerts| alerts[0].rows.len()), 0);
}

/// An aggregate that reads each element holds them all before it gives one value.
#[test]
fn elements_that_an_aggregate_reads_lack_budget() {
    let many: Vec<usize> = (0..3_000).collect();
    let aggs = json!([{"name": "n", "agg": "max", "of": {"const": many}, "elements": "each"}]);
    let group = json!({"node": "group", "input": source(), "keys": [], "aggs": aggs,
        "on_empty": "row"});
    assert!(matches!(
        given(&json!({"main": group}), &events(200, user), Some(15_000)),
        Err(Lacks::Budget)
    ));
}

/// Each row that a `scan` gives out holds a copy of its state.
#[test]
fn a_scan_that_shows_a_long_list_lacks_budget() {
    let names: Vec<String> = (0..500).map(|i| format!("{i:01000}")).collect();
    let scan = state(&json!({"const": names}), &field("n"));
    assert!(matches!(
        given(&json!({"main": scan}), &events(600, user), None),
        Err(Lacks::Budget)
    ));
}

/// What later runs know of an alert is held beside the alert, its keys too.
#[test]
fn alerts_that_later_runs_know_lack_budget() {
    let alert = json!({"schedule": {"every": "1m", "lookback": "100h"}, "unit": "row",
        "dedup": {"by": [{"run": "now"}, field("n"), field("k")], "for": null}});
    let mut trace = events(20, |i| {
        let mut row = text(200_000)(i);
        row.push(("n".to_owned(), Value::Int(i64::try_from(i).unwrap())));
        row
    });
    let end = trace.times[0];
    trace.times = (0..25).map(|run| end + run * MINUTE).collect();
    let plans = json!({"main": source()});
    assert!(matches!(
        raised(&plans, &alert, &trace, None),
        Err(Lacks::Budget)
    ));
    trace.times.truncate(3);
    assert_eq!(
        raised(&plans, &alert, &trace, None).map_or(0, |all| all.len()),
        60
    );
}

/// What the caller gives is looked at first, also for a query without an alert.
#[test]
fn a_given_value_that_nests_too_deep_lacks_depth() {
    let mut deep = Value::Int(1);
    for _ in 0..10_000 {
        deep = Value::List(vec![deep]);
    }
    let deep = std::cell::RefCell::new(Some(deep));
    let trace = events(1, |_| {
        vec![("k".to_owned(), deep.borrow_mut().take().unwrap())]
    });
    assert!(matches!(
        given(&json!({"main": source()}), &trace, None),
        Err(Lacks::Depth)
    ));
}
