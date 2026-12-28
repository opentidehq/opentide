//! What costs too much ends with what it lacks, and never with the stack or
//! the memory (specs/mir.md, "In full").
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    reason = "a module that does not load fails the test"
)]

use opentide_mir::{
    Environment, Event, Lacks, Picks, RaisedAlert, Row, Trace, Value, evaluate, read, to_json,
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

/// The sine of a huge number takes a third of a second, that of 1 none to speak of.
#[test]
fn sines_of_huge_numbers_lack_budget() {
    let sine = |of: f64| {
        let plans = json!({"main": with(&source(), "s", &call("sin", &json!([{"field": "n"}])))});
        let trace = events(100, |_| vec![("n".to_owned(), Value::Real(of.to_bits()))]);
        given(&plans, &trace, Some(500_000)).map_or(0, |alerts| alerts[0].rows.len())
    };
    assert_eq!(sine(1.0), 100);
    assert_eq!(sine(1e308), 0);
}

/// Twenty rows that each compute one number take what it costs twenty times, and
/// little else. A value that lies beside half way between two doubles is paid
/// again for each try.
#[test]
fn a_number_costs_what_it_takes() {
    let two = f64::from(2_u8);
    let real = |of: f64| Value::Real(of.to_bits());
    let one = |name: &str| call(name, &json!([field("a")]));
    let both = |name: &str| call(name, &json!([field("a"), field("b")]));
    let mut to_ten = one("log");
    to_ten["base"] = json!(10);
    let mut each = one("exp");
    each["lists"] = json!("each");
    let list = Value::List(vec![real(1.0), real(1.0), real(1.0)]);
    for (of, a, b, steps) in [
        (one("sqrt"), real(2.0), Value::Missing, 302),
        (one("sin"), real(1.0), Value::Missing, 900),
        (one("cos"), real(two.powi(300)), Value::Missing, 60_900),
        (one("tan"), Value::Int(1), Value::Missing, 900),
        // 0 is written with no exponent, and is not far away for that.
        (one("asin"), real(0.0), Value::Missing, 4_000),
        (one("acos"), real(two.powi(-10)), Value::Missing, 4_300),
        (one("atan"), Value::Int(1024), Value::Missing, 4_300),
        (both("atan2"), real(0.0), real(1.0), 4_500),
        (both("atan2"), real(1.0), real(two.powi(-10)), 4_800),
        (one("exp"), real(1.0), Value::Missing, 600),
        (
            one("exp"),
            real(0.937_500_000_523_676_5),
            Value::Missing,
            600 + 144 * 144,
        ),
        (each, list, Value::Missing, 3 * 600),
        (one("log"), real(two.powi(100)), Value::Missing, 600),
        (to_ten, real(two.powi(-100)), Value::Missing, 1_550),
        (both("pow"), real(2.5), real(3.5), 1_202),
        (both("pow"), Value::Int(3), Value::Int(-5), 1_202),
        (both("pow"), Value::Int(3), Value::Int(5), 0),
        (one("sin"), Value::Missing, Value::Missing, 0),
    ] {
        let name = format!("{of} of {}, {}", to_json(&a), to_json(&b));
        let trace = events(20, |_| {
            [("a", &a), ("b", &b)]
                .into_iter()
                .filter(|(_, v)| !matches!(v, Value::Missing))
                .map(|(k, v)| (k.to_owned(), again(v)))
                .collect()
        });
        let plans = json!({"main": with(&source(), "s", &of)});
        let is_enough = |budget| given(&plans, &trace, Some(budget)).is_ok();
        assert!(steps == 0 || !is_enough(20 * steps), "{name} costs less");
        assert!(is_enough(20 * steps + 1_000), "{name} costs more");
    }
}

/// The root of a variance costs more when doubles are in it, and most when they are
/// far from each other.
#[test]
fn a_deviation_costs_what_it_takes() {
    let plan = json!({"node": "group", "input": source(), "keys": [], "on_empty": "none",
        "aggs": [{"name": "d", "agg": "stdev", "of": field("a"), "over": "sample"}]});
    for (one, other, steps) in [
        (Value::Int(1), Value::Int(4), 400),
        (Value::Real(0x3ff0 << 48), Value::Real(0x4010 << 48), 1_000),
        (Value::Real(1), Value::Real(0x7fe0 << 48), 6_000),
    ] {
        let trace = events(2, |i| {
            vec![("a".to_owned(), again(if i == 0 { &one } else { &other }))]
        });
        let is_enough = |budget| given(&json!({"main": plan}), &trace, Some(budget)).is_ok();
        assert!(!is_enough(steps), "{} costs less", to_json(&other));
        assert!(is_enough(steps + 300), "{} costs more", to_json(&other));
    }
}

/// The same value once more.
fn again(of: &Value) -> Value {
    match of {
        Value::Int(n) => Value::Int(*n),
        Value::Real(bits) => Value::Real(*bits),
        Value::List(all) => Value::List(all.iter().map(again).collect()),
        _ => Value::Missing,
    }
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
    // Past the limit, and no deeper than Windows can drop it on a thread's stack.
    for _ in 0..1_000 {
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

/// Rows in no order, each of a group of its own.
fn scattered(i: usize) -> Row {
    let n = i64::try_from(i * 7_919 % 20_000).unwrap();
    vec![("n".to_owned(), Value::Int(n))]
}

/// A group is found by halving the keys that stand in order. Were each row
/// compared with every group before it, this would run into the runner's time
/// limit.
#[test]
fn many_groups_are_evaluated() {
    let group = json!({"node": "group", "input": source(), "keys": [["k", field("n")]],
        "aggs": [{"name": "c", "agg": "count"}], "missing_key": "drop"});
    let trace = events(100_000, |i| {
        let n = i64::try_from(i * 7_919 % 100_000).unwrap();
        vec![("n".to_owned(), Value::Int(n))]
    });
    let got = given(&json!({"main": group}), &trace, None).ok().unwrap();
    let int = |of: &Value| {
        let Value::Int(n) = of else {
            panic!("no integer")
        };
        *n
    };
    let mut keys: Vec<i64> = Vec::new();
    for row in &got[0].rows {
        assert_eq!(int(&row.row[0].1), 1);
        keys.push(int(&row.row[1].1));
    }
    keys.sort_unstable();
    assert_eq!(keys, (0..100_000).collect::<Vec<i64>>());
}

/// A long search takes steps: each of these compares far more than it reads.
#[test]
fn long_searches_lack_budget() {
    let stars = "*a".repeat(300);
    let dots = vec!["a"; 400].join(".");
    let object: serde_json::Map<String, Json> =
        (0..3_000).map(|i| (format!("{i:x}"), json!(0))).collect();
    let object = Json::Object(object).to_string();
    let columns: Vec<Json> = (0..600)
        .map(|i| json!([format!("{i:050}"), {"const": 1}]))
        .collect();
    let map = |of: Json| {
        let mut map = json!({"node": "map", "input": source(), "set": []});
        map.as_object_mut()
            .unwrap()
            .extend(of.as_object().unwrap().clone());
        map
    };
    let apply = json!({"node": "apply", "input": source(), "params": [], "kind": "left",
        "plan": {"node": "source", "name": stars}});
    let present = |name: &str| json!({"present": field(name)});
    let inside = json!({"any": vec![present("l.x"); 200]});
    let glob = json!({"test": field("t"), "op": "glob", "values": [{"const": stars}],
        "case": "exact", "missing": false});
    let word = json!({"test": field("t"), "op": "word", "values": [{"const": "a".repeat(1_000)}],
        "case": "full", "missing": false, "tokenizer": "uax29", "part": "whole"});
    let filter = |of: Json| json!({"node": "filter", "input": source(), "where": of});
    let cases = [
        ("a wildcard name of a source", apply),
        (
            "a wildcard name of a column",
            map(json!({"drop_like": [stars]})),
        ),
        ("a name with many dots", filter(present(&dots))),
        ("a name read in each element", filter(inside)),
        ("a pattern", filter(glob)),
        ("words", filter(word)),
        (
            "the names of an object",
            map(json!({"set": [["a", call("size",
            &json!([call("parse_json", &json!([{"const": object}]))]))]]})),
        ),
        ("the names of a row", map(json!({"set": columns}))),
    ];
    let trace = events(100, |_| {
        vec![
            ("t".to_owned(), Value::Str("a".repeat(2_000))),
            (
                "l".to_owned(),
                Value::List((0..1_000).map(Value::Int).collect()),
            ),
            ("a".repeat(300), Value::Int(1)),
        ]
    });
    for (what, plan) in cases {
        let plans = json!({"main": plan});
        let got = given(&plans, &trace, Some(50_000));
        assert!(matches!(got, Err(Lacks::Budget)), "{what}");
        assert!(given(&plans, &trace, None).is_ok(), "{what}");
    }
}

/// What a run compares with earlier ones takes steps too: its alerts, its
/// guardrails and its schedule.
#[test]
fn long_histories_lack_budget() {
    let schedule = json!({"every": "1m", "lookback": "100h"});
    let seconds: Vec<String> = (1..2_000).map(|s| format!("{s}s")).collect();
    let cases = [
        (
            "alerts by their events",
            json!({"schedule": schedule, "unit": "row",
            "dedup": {"by": "events", "for": null}}),
        ),
        (
            "guardrails",
            json!({"schedule": schedule, "unit": "row",
            "guardrails": vec![json!({"n": 100_000_000, "per": "100h"}); 200]}),
        ),
        (
            "reruns",
            json!({"schedule": {"every": "1m", "lookback": "5m", "reruns": seconds},
            "unit": "row"}),
        ),
    ];
    let mut trace = events(100, user);
    let end = trace.times[0];
    trace.times = (0..40).map(|run| end + run * MINUTE).collect();
    let plans = json!({"main": source()});
    for (what, alert) in cases {
        let got = raised(&plans, &alert, &trace, Some(25_000));
        assert!(matches!(got, Err(Lacks::Budget)), "{what}");
    }
}

/// Alerts that several events stand behind take longer to compare than those of
/// one, and 28,000 of them took 18 s.
#[test]
fn alerts_of_several_events_lack_budget() {
    let group = json!({"node": "group", "input": source(), "keys": [["u", field("n")]],
        "aggs": [{"name": "c", "agg": "count"}], "missing_key": "drop"});
    let alert = json!({"schedule": {"every": "5m", "lookback": "10000h"}, "unit": "row",
        "dedup": {"by": "events", "for": "24h"}});
    let of = |events_each: usize| {
        events(2_000 * events_each, move |i| {
            let n = i64::try_from(i / events_each).unwrap();
            vec![("n".to_owned(), Value::Int(n))]
        })
    };
    let plans = json!({"main": group});
    let got = |each: usize, budget: u64| raised(&plans, &alert, &of(each), Some(budget));
    assert!(got(1, 150_000).is_ok_and(|all| all.len() == 2_000));
    assert!(matches!(got(3, 280_000), Err(Lacks::Budget)));
    assert!(got(3, 450_000).is_ok_and(|all| all.len() == 2_000));
}

/// Two rows without an event are the same when all their columns are, so wide
/// ones take longer to find in a sequence.
#[test]
fn wide_rows_without_events_lack_budget() {
    let input = json!({"node": "map", "input": {"node": "reference", "name": "t",
        "columns": ["z"]}, "set": [["$time", {"const": "2026-01-01T00:00:00Z", "type": "time"}]]});
    let step = |name: &str| json!({"name": name, "input": input, "by": [field("z")]});
    let text = module(
        &json!({"main": sequence(&json!([step("a"), step("b")]), "one")}),
        &Json::Null,
    );
    let module = read(&text).unwrap_or_else(|why| panic!("{why:?}"));
    let given = |wide: usize, last: &str| {
        let row = |i: i64| {
            let mut row: Row = (0..wide)
                .map(|k| (format!("c{k:03}"), Value::Str("x".repeat(40))))
                .collect();
            row.push((last.to_owned(), Value::Int(i)));
            row.push(("z".to_owned(), Value::Int(i)));
            row.sort_by(|a, b| a.0.cmp(&b.0));
            row
        };
        let env = Environment {
            references: vec![("t".to_owned(), (0..300).map(row).collect())],
            boxes: Vec::new(),
            open: Vec::new(),
            pick: Some(Picks::First),
            exact: true,
            budget: Some(FEW),
        };
        evaluate(&module, &events(0, user), &env)
    };
    assert!(given(1, "y").is_ok());
    assert!(matches!(given(60, "y"), Err(Lacks::Budget)));
    // Where the first column differs, the others are not read.
    assert!(given(60, "a").is_ok());
}

/// A long constant is copied for each row that reads it.
#[test]
fn long_constants_lack_budget() {
    let test = |long: usize| {
        let values: Vec<Json> = (0..20)
            .map(|i| json!({"const": format!("{}{i}", "x".repeat(long))}))
            .collect();
        json!({"main": {"node": "filter", "input": source(), "where": {"test": field("u"),
            "op": "eq", "values": values, "case": "exact", "missing": false}}})
    };
    let trace = events(300, user);
    assert!(given(&test(100), &trace, Some(100_000)).is_ok());
    assert!(matches!(
        given(&test(200_000), &trace, Some(100_000)),
        Err(Lacks::Budget)
    ));
    // The time a list takes goes into its parts, not into its bytes.
    let list = json!({"main": {"node": "map", "input": source(), "set": [["l",
        {"call": "coalesce", "args": vec![json!({"const": vec!["a"; 1_000]}); 5]}]]}});
    assert!(matches!(
        given(&list, &trace, Some(500_000)),
        Err(Lacks::Budget)
    ));
}

/// Alerts of a rule by key are compared with each other, at the price of a
/// short key, and one that joins those that are open at a higher one.
#[test]
fn alerts_by_key_take_the_steps_of_comparing_them() {
    let trace = events(3_000, |i| {
        let mut row = scattered(i);
        row.extend(user(i));
        row
    });
    let got = |dedup: Json, budget: u64| {
        let alert = json!({"schedule": {"every": "5m", "lookback": "10000h"}, "unit": "row",
            "dedup": dedup});
        raised(&json!({"main": source()}), &alert, &trace, Some(budget))
    };
    let same = || json!({"by": [field("n")], "for": "24h"});
    assert!(got(same(), 400_000).is_ok_and(|all| all.len() == 3_000));
    assert!(matches!(got(same(), 120_000), Err(Lacks::Budget)));
    // Columns that all alerts have alike are compared before the last tells.
    let more: Vec<Json> = (0..8).map(|_| field("u")).chain([field("n")]).collect();
    let wide = || json!({"by": more, "for": "24h"});
    assert!(got(wide(), 800_000).is_ok_and(|all| all.len() == 3_000));
    assert!(matches!(got(wide(), 350_000), Err(Lacks::Budget)));
    let joins = || json!({"by": [field("n")], "open_for": "24h", "at_most": "24h"});
    assert!(got(joins(), 2_000_000).is_ok_and(|all| all.len() == 3_000));
    assert!(matches!(got(joins(), 600_000), Err(Lacks::Budget)));
}

/// A frame that grows reads each long text again for every row.
#[test]
fn a_running_aggregate_of_long_texts_lacks_budget() {
    let main = json!({"main": running("max")});
    let trace = events(200, text(20_000));
    assert!(matches!(
        given(&main, &trace, Some(700_000)),
        Err(Lacks::Budget)
    ));
}

/// Alerts are compared with each other only where the rule asks, and a text
/// that holds back later ones is a short comparison.
#[test]
fn many_alerts_of_an_ordinary_rule_are_evaluated() {
    let schedule = json!({"every": "5m", "lookback": "1000h"});
    let suppressed = json!({"schedule": schedule, "unit": "row", "suppression": {
        "by": [field("u")], "missing_key": "same", "what": "alert", "for": "1h"}});
    let cases = [
        (json!({"schedule": schedule, "unit": "row"}), 10_000),
        (suppressed, 3_000),
    ];
    for (alert, many) in cases {
        let got = raised(
            &json!({"main": source()}),
            &alert,
            &events(many, user),
            None,
        );
        assert!(got.is_ok_and(|all| !all.is_empty()), "{alert}");
    }
}

/// Each of these reads or compares something long again and again.
#[test]
fn long_values_read_again_lack_budget() {
    let long = "x".repeat(10_000);
    let key = format!("{}{{}}", "k".repeat(4_000));
    let test = |op: &str| {
        json!({"node": "filter", "input": source(), "where": {"test": {"const": long},
            "op": op, "values": vec![json!({"const": "q"}); 400], "case": "ascii",
            "missing": false}})
    };
    let map = |of: Json| json!({"node": "map", "input": source(), "keep": [], "set": vec![json!(["a", of]); 1]});
    let present = json!({"present": field("m.b.x")});
    let by_key = |pick: &str| {
        let step = |name: &str| json!({"name": name, "input": source(), "by": [field("k")]});
        sequence(&json!([step("a"), step("b")]), pick)
    };
    let firsts: Vec<Json> = (0..50)
        .map(|i| {
            json!({"name": format!("f{i}"), "agg": "first", "of": field("n"),
            "order": [{"by": field("k"), "dir": "asc", "missing": "first"}]})
        })
        .collect();
    let cases = [
        ("a short value against a long text", test("eq")),
        ("a prefix of a long text", test("prefix")),
        (
            "characters looked for among many",
            map(json!({"call": "trim",
            "args": [{"const": long}], "chars": format!("{}x", "a".repeat(10_000))})),
        ),
        (
            "a list inside a map",
            json!({"node": "filter", "input": source(),
            "where": {"any": vec![present; 100]}}),
        ),
        (
            "links with long keys",
            json!({"node": "path", "link": source(), "from": field("k"),
            "to": field("k"), "min": 1, "max": 1, "as": ["first", "last", "hops"]}),
        ),
        ("a sequence by long keys", by_key("every")),
        (
            "rows ordered by long keys",
            json!({"node": "group", "input": source(), "keys": [],
            "aggs": firsts, "on_empty": "row"}),
        ),
    ];
    let trace = events(300, |i| {
        let inside = Value::List((0..5_000).map(Value::Int).collect());
        vec![
            (
                "k".to_owned(),
                Value::Str(key.replace("{}", &i.to_string())),
            ),
            ("n".to_owned(), Value::Int(1)),
            ("m".to_owned(), Value::Map(vec![("b".to_owned(), inside)])),
        ]
    });
    for (what, plan) in cases {
        let got = given(&json!({"main": plan}), &trace, Some(60_000));
        assert!(matches!(got, Err(Lacks::Budget)), "{what}");
    }
}

/// A quotient that is rounded down is made with numbers of any size.
#[test]
fn many_divisions_lack_budget() {
    let divide = json!({"call": "divide", "args": [field("u"), {"const": 7}], "result": "floor"});
    let set: Vec<Json> = (0..100).map(|i| json!([format!("c{i}"), divide])).collect();
    let map = json!({"node": "map", "input": source(), "set": set});
    assert!(matches!(
        given(&json!({"main": map}), &events(200, user), Some(200_000)),
        Err(Lacks::Budget)
    ));
}

/// This many columns, each the same call of an event's text or time.
fn calls_on_events(many: usize, of: &Json, text: &str, budget: u64) -> Result<(), Lacks> {
    let set: Vec<Json> = (0..many).map(|i| json!([format!("c{i}"), of])).collect();
    let map = json!({"node": "map", "input": source(), "set": set});
    let trace = events(20, |i| {
        vec![
            (
                "at".to_owned(),
                Value::Time(i64::try_from(i).unwrap() * MINUTE),
            ),
            ("t".to_owned(), Value::Str(text.to_owned())),
        ]
    });
    given(&json!({"main": map}), &trace, Some(budget)).map(|_| ())
}

/// A digest reads every byte many times over, and a format is read again for
/// each date. A row of an ordinary rule has a few of each.
#[test]
fn digests_and_dates_take_the_steps_they_need() {
    let long = "4a4a".repeat(2_500);
    let days = "%A".repeat(500);
    let named = "%B".repeat(500);
    let month = "January".repeat(500);
    let zone = "Europe/Paris";
    let on = |name: &str, with: &Json| {
        let mut of =
            json!({"call": name, "args": [field(if name == "format_time" { "at" } else { "t" })]});
        of.as_object_mut()
            .unwrap()
            .extend(with.as_object().unwrap().clone());
        of
    };
    let digest = on("hash", &json!({"algorithm": "sha512"}));
    let hexadecimal = on("hex_decode", &json!({}));
    let written = on("format_time", &json!({"format": days, "zone": zone}));
    let read = on("parse_time", &json!({"format": named, "zone": zone}));
    for (of, text, budget) in [
        (&digest, &long, 150_000),
        (&hexadecimal, &long, 100_000),
        (&written, &long, 200_000),
        (&read, &month, 200_000),
    ] {
        let many = calls_on_events(100, of, text, budget);
        assert!(matches!(many, Err(Lacks::Budget)), "{:.80}", of.to_string());
        let few = calls_on_events(5, of, text, budget);
        assert!(few.is_ok(), "{:.80}", of.to_string());
    }
}

/// The hours of a rule are in a zone, whose file each run reads for each of them.
#[test]
fn many_hours_in_which_no_run_is_lack_budget() {
    let never = json!({"days": [1, 2, 3, 4, 5, 6, 7], "from": "03:00", "to": "03:01", "zone": "Europe/Paris"});
    let plans = json!({"main": source()});
    let mut trace = events(1, scattered);
    let end = trace.times[0];
    trace.times = (0..100).map(|run| end + run).collect();
    for (hours, enough) in [(1, true), (200, false)] {
        let alert = json!({"schedule": {"every": "1m", "lookback": "1m"}, "unit": "row",
            "active": vec![never.clone(); hours]});
        let r = raised(&plans, &alert, &trace, Some(20_000));
        assert_eq!(r.is_ok(), enough, "{hours} hours");
        assert!(enough || matches!(r, Err(Lacks::Budget)));
    }
}

/// Later runs compare every event with every alert that they know.
#[test]
fn events_that_known_alerts_consume_lack_budget() {
    let alert = json!({"schedule": {"every": "1m", "lookback": "100h"}, "unit": "row",
        "consumes": {"per": [field("n")]}});
    let mut trace = events(300, scattered);
    let end = trace.times[0];
    trace.times = (0..100).map(|run| end + run * MINUTE).collect();
    let plans = json!({"main": source()});
    assert!(matches!(
        raised(&plans, &alert, &trace, Some(100_000)),
        Err(Lacks::Budget)
    ));
}

/// Names of a JSON object are compared with those of the same object, and a
/// colon in a text is no name.
#[test]
fn ordinary_json_is_evaluated() {
    let record = json!({"at": "2026-01-02T03:04:05Z", "ip": "2001:db8:0:0:0:0:0:1",
        "url": "https://example.com:8443/a"});
    let raw = json!({"records": vec![record; 40]}).to_string();
    let parsed = call("parse_json", &json!([field("raw")]));
    let map = json!({"node": "map", "input": source(), "keep": [],
        "set": [["n", call("size", &json!([parsed]))]]});
    let trace = events(1_000, |_| vec![("raw".to_owned(), Value::Str(raw.clone()))]);
    assert!(given(&json!({"main": map}), &trace, Some(2_000_000)).is_ok());
}

/// A rule that runs every five minutes for a day, and raises 100 alerts a run.
#[test]
fn a_day_of_deduplicated_alerts_is_evaluated() {
    let alert = json!({"schedule": {"every": "5m", "lookback": "5m"}, "unit": "row",
        "dedup": {"by": [field("n"), field("k")], "for": "1h"}});
    let mut trace = events(28_800, |i| {
        vec![
            ("n".to_owned(), Value::Int(i64::try_from(i).unwrap())),
            ("k".to_owned(), Value::Str(format!("host-{}", i % 50))),
        ]
    });
    for (i, event) in trace.events.iter_mut().enumerate() {
        event.time = i64::try_from(i).unwrap() * (MINUTE / 20);
        event.arrived = event.time;
    }
    trace.times = (1..=288).map(|run| run * 5 * MINUTE).collect();
    assert!(raised(&json!({"main": source()}), &alert, &trace, None).is_ok());
}

/// Ordinary rules on many events, each at the default budget.
#[test]
fn ordinary_rules_on_many_events_are_evaluated() {
    let words: Vec<Json> = (0..100)
        .map(|i| json!({"const": format!("word{i}")}))
        .collect();
    let keywords = json!({"node": "filter", "input": source(), "where": {"test": field("t"),
        "op": "contains", "values": words, "case": "ascii", "missing": false}});
    let running = json!({"node": "window", "input": source(), "partition": [], "order": by_time(),
        "frame": {"rows": [null, 0]},
        "aggs": [{"name": "s", "agg": "sum", "of": field("n")}]});
    let step = |name: &str, times: u32| {
        json!({"name": name, "input": source(),
        "by": [field("u")], "times": times})
    };
    let mut sequence = sequence(&json!([step("a", 10), step("b", 1)]), "one");
    sequence["within"] = json!("1h");
    sequence["edge"] = json!("stays");
    let rows = |i: usize| {
        vec![
            ("t".to_owned(), Value::Str("x".repeat(500))),
            ("n".to_owned(), Value::Int(i64::try_from(i).unwrap())),
            ("u".to_owned(), Value::Int(i64::try_from(i % 100).unwrap())),
        ]
    };
    for (what, plan, many) in [
        ("keywords", keywords, 500),
        ("a running sum", running, 4_000),
        ("a sequence", sequence, 1_000),
    ] {
        let got = given(&json!({"main": plan}), &events(many, rows), None);
        assert!(got.is_ok(), "{what}");
    }
}

/// A stream rule reads for each event only what its lookback holds.
#[test]
fn a_stream_over_many_events_is_evaluated() {
    let alert = json!({"schedule": {"stream": true, "lookback": "1h"}, "unit": "row"});
    let plans = json!({"main": source()});
    let got = raised(&plans, &alert, &events(3_000, user), Some(600_000));
    assert!(got.is_ok_and(|all| !all.is_empty()));
}

/// One occurrence of a sequence nests as deep as the rows it takes.
#[test]
fn a_step_of_many_rows_lacks_depth() {
    let steps = json!([{"name": "a", "input": source(), "by": [], "times": 400}]);
    assert!(matches!(
        given(
            &json!({"main": sequence(&steps, "one")}),
            &events(1_000, user),
            None
        ),
        Err(Lacks::Depth)
    ));
}

/// Rules that read more than their size tells, each with a budget that is a
/// fraction of what it takes.
#[test]
fn what_is_read_again_takes_steps() {
    let set = |of: Json| -> Vec<Json> { (0..20).map(|i| json!([format!("c{i}"), of])).collect() };
    let map = |of: Json| json!({"node": "map", "input": source(), "keep": [], "set": set(of)});
    let counts: Vec<Json> = (0..50)
        .map(|i| json!({"name": format!("c{i}"), "agg": "count"}))
        .collect();
    let cases = [
        (
            "each count of a window",
            json!({"node": "window", "input": source(), "partition": [], "order": [],
                "frame": "all", "aggs": counts}),
            1_000,
            30_000,
        ),
        (
            "quotients of durations",
            map(json!({"call": "divide", "args": [field("d"), field("e")], "result": "real"})),
            200,
            100_000,
        ),
        (
            "products of doubles that are far from each other",
            map(json!({"call": "multiply", "args": [{"const": 1e300}, {"const": 1e-300}]})),
            200,
            100_000,
        ),
        (
            "a long text read as a number for each value",
            json!({"node": "filter", "input": source(), "where": {"test": {"const": "1".repeat(4_000)},
                "op": "prefix", "values": vec![json!({"const": "2"}); 200], "case": "exact",
                "as": "number", "missing": false}}),
            100,
            100_000,
        ),
    ];
    let rows = |_: usize| {
        vec![
            ("d".to_owned(), Value::Duration(7 * MINUTE)),
            ("e".to_owned(), Value::Duration(3 * MINUTE)),
        ]
    };
    for (what, plan, many, few) in cases {
        let plans = json!({"main": plan});
        let trace = events(many, rows);
        assert!(
            matches!(given(&plans, &trace, Some(few)), Err(Lacks::Budget)),
            "{what}"
        );
        assert!(given(&plans, &trace, None).is_ok(), "{what}");
    }
}

/// Alerts are compared with those of earlier runs that still last, and those
/// that no longer do are nearly free.
#[test]
fn alerts_that_earlier_runs_raised_take_steps() {
    let by = json!([{"run": "now"}, field("n")]);
    let dedup = |lasts: &str| json!({"dedup": {"by": by, "for": lasts}});
    let suppression = |lasts: &str| {
        json!({"suppression": {"by": by, "missing_key": "drop",
        "what": "alert", "for": lasts}})
    };
    let mut trace = events(60, |i| {
        vec![("n".to_owned(), Value::Int(i64::try_from(i).unwrap()))]
    });
    let end = trace.times[0];
    trace.times = (0..60).map(|run| end + run * 5 * MINUTE).collect();
    let plans = json!({"main": source()});
    for (what, lasting, over) in [
        ("dedup", dedup("7d"), dedup("5m")),
        ("suppression", suppression("7d"), suppression("5m")),
    ] {
        let run = |part: &Json| {
            let mut alert =
                json!({"schedule": {"every": "5m", "lookback": "1000h"}, "unit": "row"});
            alert
                .as_object_mut()
                .unwrap()
                .extend(part.as_object().unwrap().clone());
            raised(&plans, &alert, &trace, Some(100_000))
        };
        assert!(matches!(run(&lasting), Err(Lacks::Budget)), "{what}");
        assert!(run(&over).is_ok(), "{what} that is over");
    }
}

/// A running mean of doubles is an ordinary rule, and takes few steps for each.
#[test]
fn a_running_mean_of_doubles_is_evaluated() {
    let running = json!({"node": "window", "input": source(), "partition": [], "order": by_time(),
        "frame": {"rows": [null, 0]},
        "aggs": [{"name": "a", "agg": "avg", "of": field("r")}]});
    let trace = events(2_000, |i| {
        let r = f64::from(u32::try_from(i).unwrap()) * 0.25;
        vec![("r".to_owned(), Value::Real(r.to_bits()))]
    });
    assert!(given(&json!({"main": running}), &trace, Some(8_000_000)).is_ok());
}

/// The rows of a running `scan` have the events of all rows before them behind
/// them. They stand once, and not for each row.
#[test]
fn a_scan_that_counts_every_row_is_evaluated() {
    let count = call("add", &json!([field("n"), {"const": 1}]));
    let scan = state(&json!({"const": 0}), &count);
    let got = given(&json!({"main": scan}), &events(5_000, user), Some(FEW));
    let got = got.unwrap_or_else(|_| panic!("it lacks something"));
    let rows = &got[0].rows;
    assert_eq!(rows.len(), 5_000);
    let mut many: Vec<usize> = rows.iter().map(|r| r.behind.names().len()).collect();
    many.sort_unstable();
    // Its own event stands once, though it set the row's state too.
    assert_eq!((many[0], many[4_999]), (1, 5_000));
    let last = rows.iter().find(|r| r.behind.has("e4999")).unwrap();
    assert!((0..5_000).all(|i| last.behind.has(&format!("e{i}"))));
    assert!(!last.behind.has("e5000"));
}

/// Rows that stand 16 times and are then grouped have the same events behind
/// them as before, so 12 plans of it cost what they read, also where a join
/// looks each of them up.
#[test]
fn an_event_stands_once_behind_a_row() {
    let copies: Vec<u32> = (0..16).collect();
    let mut plans = chain(13, |before| {
        let many = json!({"node": "expand", "columns": [["copies", "each"]],
            "missing": "drop", "empty": "drop",
            "input": with(&before, "copies", &json!({"const": copies}))});
        grouped(&many)
    });
    let got = given(&plans, &events(1, user), Some(FEW)).map_or(0, |all| {
        let behind = &all[0].rows[0].behind;
        behind.names().len()
    });
    assert_eq!(got, 1);
    plans["main"] = json!({"node": "join", "kind": "semi", "left": source(),
        "right": {"node": "ref", "plan": "p12"}, "on": [[field("u"), field("u")]],
        "missing_key": "drop"});
    assert!(given(&plans, &events(1, user), Some(FEW)).is_ok());
}

/// Its rows, counted by `u`.
fn grouped(input: &Json) -> Json {
    json!({"node": "group", "input": input, "keys": [["u", field("u")]],
        "missing_key": "drop", "aggs": [{"name": "n", "agg": "count"}]})
}

/// Rules that people write, whose rows have many events behind them.
#[test]
fn rows_with_many_events_behind_them_are_evaluated() {
    let ten = |i: usize| {
        let n = i64::try_from(i).unwrap();
        vec![("u".to_owned(), Value::Int(n % 10))]
    };
    let trace = events(20_000, ten);
    let plans = json!({"main": grouped(&source())});
    let schedule = json!({"every": "5m", "lookback": "10000h"});
    let mut twice = events(20_000, ten);
    twice.times.push(twice.times[0] + 5 * MINUTE);
    for (what, alert, trace, alerts) in [
        (
            "an alert for each set of events",
            json!({"schedule": schedule, "unit": "event"}),
            &trace,
            10,
        ),
        (
            "alerts that are the same by their events",
            json!({"schedule": schedule, "unit": "row", "dedup": {"by": "events", "for": "24h"}}),
            &twice,
            10,
        ),
    ] {
        let got = raised(&plans, &alert, trace, Some(FEW)).map(|all| all.len());
        assert!(matches!(got, Ok(many) if many == alerts), "{what}");
    }
}

/// The last `last` rows of a `scan` that counts the events of one half, which
/// have nearly the same events behind them.
fn running_rows(half: i64, count: i64, last: i64) -> Json {
    let half = json!({"test": field("half"), "op": "eq", "values": [{"const": half}], "missing": "unknown"});
    let own = json!({"node": "filter", "input": source(), "where": half});
    let mut scan = state(
        &json!({"const": 0}),
        &call("add", &json!([field("n"), {"const": 1}])),
    );
    scan["input"] = json!({"node": "map", "input": own, "keep": ["u"], "set": []});
    scan["emit"] = json!({"test": field("n"), "op": "gt",
        "values": [{"const": count / 2 - last}], "missing": "unknown"});
    scan
}

/// The events of two halves, one after the other in turn.
fn halved(i: usize) -> Row {
    let half = Value::Int(i64::try_from(i % 2).unwrap());
    vec![("u".to_owned(), Value::Int(1)), ("half".to_owned(), half)]
}

/// What brings together, holds or compares the events behind rows takes steps:
/// rows share them, so they can be far more than the rows. Each is evaluated
/// with the steps it takes, and lacks some with a few less, so none of them is
/// left out.
#[test]
fn events_behind_rows_take_steps() {
    let trace = events(2_000, halved);
    let mut twice = events(2_000, halved);
    twice.times.push(twice.times[0] + 5 * MINUTE);
    let mut tens = events(2_000, |i| {
        vec![("u".to_owned(), Value::Int(i64::try_from(i).unwrap() % 10))]
    });
    let end = tens.times[0];
    tens.times = (0..20).map(|run| end + run * 5 * MINUTE).collect();

    let left = |last| running_rows(0, 2_000, last);
    let right = |last| running_rows(1, 2_000, last);
    let both = json!({"node": "union", "inputs": [left(100), right(100)]});
    let join = json!({"node": "join", "kind": "inner", "left": left(20), "right": right(20),
        "on": [[field("u"), field("u")]], "missing_key": "drop", "clash": "left"});
    let apply = json!({"node": "apply", "input": left(1), "plan": right(300), "kind": "inner",
        "params": []});
    let step = |name: &str, input: Json| {
        json!({"name": name, "input": input,
        "by": [field("u")], "times": 1})
    };
    let steps = json!([step("a", left(100)), step("b", right(100))]);
    let rule = |more: Json| {
        let mut alert = json!({"schedule": {"every": "5m", "lookback": "10000h"}, "unit": "row"});
        let more = more.as_object().unwrap().clone();
        alert.as_object_mut().unwrap().extend(more);
        alert
    };
    let same = rule(json!({"dedup": {"by": "events", "for": "24h"}}));
    let all = state(
        &json!({"const": 0}),
        &call("add", &json!([field("n"), {"const": 1}])),
    );
    let none = Json::Null;
    let mut wrong = Vec::new();
    for (what, plan, alert, trace, takes) in [
        ("join", &join, &none, &trace, 304_615),
        ("apply", &apply, &none, &trace, 220_613),
        ("group", &grouped(&both), &none, &trace, 68_581),
        (
            "sequence",
            &sequence(&steps, "one"),
            &none,
            &trace,
            1_264_649,
        ),
        (
            "unit event",
            &both,
            &rule(json!({"unit": "event"})),
            &trace,
            1_227_586,
        ),
        (
            "unit run",
            &both,
            &rule(json!({"unit": "run"})),
            &trace,
            45_508,
        ),
        ("all rows", &all, &none, &trace, 38_904),
        (
            "all rows in an alert",
            &all,
            &rule(json!({"unit": "run"})),
            &trace,
            44_537,
        ),
        ("dedup", &both, &same, &trace, 212_980),
        ("dedup of two runs", &both, &same, &twice, 759_872),
        (
            "consumes",
            &grouped(&source()),
            &rule(json!({"consumes": {"per": [field("u")]}})),
            &tens,
            66_849,
        ),
    ] {
        let plans = json!({"main": plan});
        let with = |steps| raised(&plans, alert, trace, Some(steps));
        if with(takes + takes / 50).is_err() {
            wrong.push(format!("{what} takes more"));
        }
        if !matches!(with(takes - takes / 10), Err(Lacks::Budget)) {
            wrong.push(format!("{what} takes less"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// The events behind a joined row are a set of its own, made of what the sets of
/// both rows share. Its bytes are counted, however many steps there are.
#[test]
fn joined_events_lack_memory() {
    let trace = events(8_000, halved);
    let apply = json!({"node": "apply", "input": running_rows(0, 8_000, 1),
        "plan": running_rows(1, 8_000, 3_900), "kind": "inner", "params": []});
    assert!(matches!(
        given(&json!({"main": apply}), &trace, Some(u64::MAX)),
        Err(Lacks::Budget)
    ));
}

/// Each event with the count of its user: the rows share the events of a user.
#[test]
fn each_event_with_its_count_is_evaluated() {
    let trace = events(3_000, |i| {
        vec![("u".to_owned(), Value::Int(i64::try_from(i).unwrap() % 30))]
    });
    let join = json!({"node": "join", "kind": "inner", "left": source(),
        "right": grouped(&source()), "on": [[field("u"), field("u")]],
        "missing_key": "drop", "clash": "left"});
    let got = given(&json!({"main": join}), &trace, Some(FEW)).map_or(0, |all| all[0].rows.len());
    assert_eq!(got, 3_000);
}

/// A day of a rule that consumes what its alerts read.
#[test]
fn an_ordinary_rule_that_consumes_is_evaluated() {
    let mut trace = events(1_700, |i| {
        vec![("u".to_owned(), Value::Int(i64::try_from(i).unwrap() % 10))]
    });
    let end = trace.times[0];
    trace.times = (0..48).rev().map(|run| end - run * 30 * MINUTE).collect();
    let alert = json!({"schedule": {"every": "5m", "lookback": "5m"}, "unit": "row",
        "consumes": {"per": [field("u")]}});
    let plans = json!({"main": grouped(&source())});
    assert!(raised(&plans, &alert, &trace, Some(4 * FEW)).is_ok());
}

/// What a run gives can go to another thread.
#[test]
fn alerts_can_be_sent() {
    fn sent<T: Send + Sync>() {}
    sent::<RaisedAlert>();
}

/// This many events whose column `k` is a text this long, each another.
fn long_texts(many: usize, long: usize) -> Trace {
    events(many, move |i| {
        let head = i.to_string();
        let text = head.clone() + &"x".repeat(long - head.len());
        vec![("k".to_owned(), Value::Str(text))]
    })
}

/// The events whose column `k` passes a test against these values.
fn tested(op: &str, values: &[Json]) -> Json {
    json!({"main": {"node": "filter", "input": source(),
        "where": {"op": op, "test": field("k"), "values": values, "missing": false,
            "case": "exact"}}})
}

/// A character that is searched takes steps in a short text too.
#[test]
fn a_keyword_search_over_short_texts_takes_steps() {
    let words: Vec<Json> = (0..200)
        .map(|i| json!({"const": format!("evil-{i}")}))
        .collect();
    let got = given(
        &tested("contains", &words),
        &long_texts(100, 500),
        Some(40_000),
    );
    assert!(matches!(got, Err(Lacks::Budget)));
}

/// Comparing with many constants takes less than a step for each.
#[test]
fn a_test_against_many_constants_is_evaluated() {
    let numbers: Vec<Json> = (0..2_000).map(|i| json!({"const": i})).collect();
    let trace = events(1_000, |i| {
        vec![("k".to_owned(), Value::Int(i64::try_from(i).unwrap()))]
    });
    assert!(given(&tested("eq", &numbers), &trace, Some(FEW + FEW / 5)).is_ok());
}

/// Telling texts apart takes steps by their length.
#[test]
fn distinct_long_texts_take_steps() {
    let plans = json!({"main": {"node": "group", "input": source(), "keys": [],
        "aggs": [{"agg": "distinct", "of": field("k"), "name": "c"}], "missing_key": "drop",
        "on_empty": "row"}});
    let got = given(&plans, &long_texts(200, 6_400), Some(25_000));
    assert!(matches!(got, Err(Lacks::Budget)));
}

/// Alerts of one event each are told apart for `dedup` by events in little.
#[test]
fn many_alerts_deduplicated_by_events_are_evaluated() {
    let alert = json!({"schedule": {"every": "5m", "lookback": "10000h"}, "unit": "row",
        "dedup": {"by": "events", "for": "24h"}});
    let plans = json!({"main": source()});
    let got = raised(&plans, &alert, &long_texts(1_000, 4), Some(100_000));
    assert!(got.is_ok());
}

/// The rows of a result are copied, and both are counted: 150 rows of 1 MB, four
/// bytes counted for each of them, are within 1 GB once but not twice.
#[test]
fn a_result_too_large_to_copy_lacks_memory() {
    let plans = json!({"main": source()});
    assert!(given(&plans, &long_texts(100, 1_000_000), None).is_ok());
    let got = given(&plans, &long_texts(150, 1_000_000), None);
    assert!(matches!(got, Err(Lacks::Budget)));
}
