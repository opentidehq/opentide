//! What the modules of the specification's fixtures give. The proof says that
//! [`evaluate`] gives what the formal definition does; these say that the
//! definition means what the specification does.
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    reason = "a fixture that does not load fails the test"
)]

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use opentide_mir::{
    Environment, Kernel, Lacks, Picks, RaisedAlert, Row, Value, as_text, evaluate, read, time,
    to_json,
};
use serde_json::{Value as Json, json};

mod common;
use common::{environment, trace};

/// "A list of one value is that value": which of the two it is, the fixtures
/// don't say.
fn one(mut of: Vec<Json>) -> Json {
    if of.len() == 1 {
        of.remove(0)
    } else {
        Json::Array(of)
    }
}

/// A value as the fixtures write a result. "A result whose whole reals read as
/// an int": which of the two a number is, the fixtures don't say.
fn shown(of: &Value) -> Json {
    match of {
        Value::Missing => Json::Null,
        Value::Bool(b) => json!(b),
        Value::Int(n) => json!(n),
        Value::Real(bits) => plain(&json!(f64::from_bits(*bits))),
        Value::Str(s) => json!(s),
        Value::List(all) => one(all.iter().map(shown).collect()),
        Value::Map(r) => columns(r),
        Value::Time(_) | Value::Duration(_) | Value::Ip(..) => json!(as_text(of)),
    }
}

fn plain(of: &Json) -> Json {
    match of {
        Json::Array(all) => one(all.iter().map(plain).collect()),
        Json::Object(all) => all.iter().map(|(k, v)| (k.clone(), plain(v))).collect(),
        #[expect(clippy::cast_possible_truncation, reason = "it is whole and small")]
        Json::Number(n) => match n.as_f64() {
            Some(x) if n.is_f64() && x.fract() == 0.0 && x.abs() < 9e15 => json!(x as i64),
            _ => of.clone(),
        },
        _ => of.clone(),
    }
}

fn columns(of: &Row) -> Json {
    of.iter()
        .filter(|(_, v)| !matches!(v, Value::Missing))
        .map(|(name, v)| (name.clone(), shown(v)))
        .collect()
}

/// Rows or alerts as sorted texts: the events behind each, and its time and
/// columns where the fixture gives them.
fn told(at: Option<i64>, mut events: Vec<String>, columns: &Json) -> String {
    events.sort();
    events.dedup();
    let at = at.map_or_else(String::new, |at| {
        format!("{:?} ", as_text(&Value::Time(at)))
    });
    format!("{at}{events:?} {columns}")
}

/// What a fixture says of its rows or alerts.
struct Expected {
    /// Whether it gives their columns.
    columns: bool,
    /// Whether it gives their times.
    at: bool,
    told: Vec<String>,
}

fn expected(of: &Json) -> Expected {
    let of = of.as_array().unwrap();
    let mut all: Vec<String> = of
        .iter()
        .map(|r| {
            let events = r["events"].as_array().unwrap().iter();
            let columns = r.get("columns").map_or_else(|| json!({}), plain);
            told(
                r.get("at").map(|at| time(at.as_str().unwrap()).unwrap()),
                events.map(|e| e.as_str().unwrap().to_owned()).collect(),
                &columns,
            )
        })
        .collect();
    all.sort();
    Expected {
        columns: of.iter().any(|r| r.get("columns").is_some()),
        at: of.iter().any(|r| r.get("at").is_some()),
        told: all,
    }
}

/// The module with every row of a run an alert of its own; `None` when what the
/// alert reads fails the run, which this would hide.
fn row_by_row(module: &Json) -> Option<Json> {
    let mut module = module.clone();
    let alert = &module["alert"];
    if alert.is_object() {
        let keys = json!([alert["dedup"], alert["suppression"]]);
        if keys.to_string().contains(r#""on_fail":"error""#) {
            return None;
        }
        module["alert"] = json!({"schedule": alert["schedule"], "unit": "row"});
    }
    Some(module)
}

fn lacks(of: &Lacks) -> String {
    match of {
        Lacks::Open(id) => format!("open {id}"),
        Lacks::Fit(id) => format!("fit {id}"),
        Lacks::Box(name) => format!("box {name}"),
        Lacks::Reference(name) => format!("reference {name}"),
        Lacks::Pick => "pick".to_owned(),
        Lacks::Estimate => "estimate".to_owned(),
        Lacks::Order(id) => format!("order {id}"),
        Lacks::Zone(zone) => format!("zone {zone}"),
        Lacks::Function(Kernel::RealFunction) => "RealFunction".to_owned(),
        Lacks::Pattern(p) => format!("pattern {p}"),
        Lacks::Depth => "depth".to_owned(),
        Lacks::Budget => "budget".to_owned(),
        Lacks::Range => "range".to_owned(),
        Lacks::Module => "module".to_owned(),
    }
}

/// What is wrong with a fixture's rows, or its alerts, in an environment.
fn wrong(
    module: &Json,
    fixture: &Json,
    want: &Json,
    rows: bool,
    env: &Environment,
) -> Option<String> {
    let module = read(&module.to_string()).unwrap();
    let want = expected(want);
    let given = match evaluate(&module, &trace(&fixture["trace"]), env) {
        Ok(alerts) => alerts,
        Err(what) => return Some(format!("lacks {}", lacks(&what))),
    };
    let none = json!({});
    let mut got: Vec<String> = if rows {
        let rows = given.iter().flat_map(|a| &a.rows);
        rows.map(|r| {
            told(
                None,
                r.behind.names(),
                &if want.columns {
                    columns(&r.row)
                } else {
                    none.clone()
                },
            )
        })
        .collect()
    } else {
        let behind = |a: &RaisedAlert| a.rows.iter().flat_map(|r| r.behind.names()).collect();
        let shows = |a: &RaisedAlert| {
            if want.columns {
                columns(&a.payload)
            } else {
                none.clone()
            }
        };
        given
            .iter()
            .map(|a| told(want.at.then_some(a.at), behind(a), &shows(a)))
            .collect()
    };
    got.sort();
    (got != want.told).then(|| format!("gives {got:?}, not {:?}", want.told))
}

/// "Whom the engine picks": as the environment says, or in every way.
fn picks(environment: &Json) -> Vec<Picks> {
    match environment.get("pick").map(|p| p.as_str().unwrap()) {
        Some("first") => vec![Picks::First],
        Some("last") => vec![Picks::Last],
        Some(pick) => panic!("a fixture picks {pick}"),
        None => vec![Picks::First, Picks::Last, Picks::Shuffled(3)],
    }
}

#[test]
fn every_fixture_gives_what_the_specification_says() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-mir/valid");
    // Every message of a fixture: one environment must not hide another's.
    let mut said: BTreeSet<String> = BTreeSet::new();
    let mut many = 0;
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_str().unwrap().to_owned();
        let fixture: Json = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        let base = &fixture["environment"];
        for of in fixture["expect"].as_array().unwrap() {
            for pick in picks(base) {
                let env = environment(base, &of["open"], pick);
                let own = &fixture["module"];
                for (part, module) in [("rows", row_by_row(own)), ("alerts", Some(own.clone()))] {
                    let (Some(module), Some(want)) = (module, of.get(part)) else {
                        continue;
                    };
                    many += 1;
                    if let Some(what) = wrong(&module, &fixture, want, part == "rows", &env) {
                        said.insert(format!("{name} {part}: {what}"));
                    }
                }
            }
        }
    }
    assert!(many >= 500, "{many} comparisons");
    let said: Vec<String> = said.into_iter().collect();
    // What the definition does not give yet (#4928; `RealFunction`: #5234).
    // This list only shrinks.
    insta::assert_snapshot!(said.join("\n"));
}

/// A tokenizer may be open with no candidate known, and then any name is an
/// answer that can be given. One of no tokenizer is an answer that does not
/// fit, and no fault of the module.
#[test]
fn an_answer_that_names_no_tokenizer_does_not_fit() {
    let module = json!({
        "mir": "1.0", "language": "test", "profile": "test/1", "alert": null,
        "tokenizers": {"own": "[a-z#]+"},
        "plans": {"main": {
            "node": "filter",
            "input": {"node": "source", "name": "events"},
            "where": {
                "test": {"field": "u"}, "op": "word", "values": [{"const": "bob"}],
                "tokenizer": {"open": "any", "id": "cut", "reason": "nobody measured it"},
                "case": "simple", "part": "whole", "missing": false,
            },
        }},
    });
    let module = read(&module.to_string()).unwrap();
    let of = trace(&json!({
        "now": "2026-01-01T12:00:00Z",
        "events": [{
            "id": "a", "source": "events", "time": "2026-01-01T11:00:00Z",
            "fields": {"u": "bob#x"},
        }],
    }));
    let rows = |answer: &Json| {
        let env = environment(&json!({}), &json!({ "cut": answer }), Picks::First);
        evaluate(&module, &of, &env)
            .map(|alerts| alerts.iter().map(|a| a.rows.len()).sum::<usize>())
            .map_err(|what| lacks(&what))
    };
    assert_eq!(rows(&json!({"value": "letters_digits"})), Ok(1));
    assert_eq!(rows(&json!({"value": "own"})), Ok(0));
    assert_eq!(rows(&json!({"value": "words"})), Err("fit cut".to_owned()));
    assert_eq!(rows(&json!({"value": 3})), Err("fit cut".to_owned()));
}

/// "A `group` shows a whole number that fits an `int` as that `int`, also
/// inside a list or a map. […] A `payload` shows its values the same way."
#[test]
fn a_group_and_a_payload_show_whole_numbers_as_ints() {
    let shows = |unit: &str, plans: Json| {
        let mut alert = json!({"schedule": {"every": "5m", "lookback": "10m"}, "unit": unit,
            "payload": [["list", {"field": "list"}], ["map", {"field": "map"}],
                ["large", {"field": "large"}], ["least", {"field": "least"}]]});
        if unit == "group" {
            alert["group_by"] = json!([{"field": "list"}]);
        }
        let module = json!({"mir": "1.0", "language": "test", "profile": "test/1",
            "plans": plans, "alert": alert});
        let module = read(&module.to_string()).unwrap();
        let trace = trace(&json!({"now": "2026-01-01T12:00:00Z", "events": [
            {"id": "a", "source": "events", "time": "2026-01-01T11:59:00Z", "fields": {
                "list": [1.0, 2.5], "map": {"of": [-0.0, 3.0]},
                "large": 1e300, "least": -9_223_372_036_854_775_808.0}}]}));
        let env = environment(&json!({}), &json!({}), Picks::First);
        let alerts = evaluate(&module, &trace, &env).map_err(|why| lacks(&why));
        // Written out, where `1` and `1.0` are not alike.
        to_json(&Value::Map(alerts.unwrap().remove(0).payload))
    };
    let want = r#"{"list":[1,2.5],"map":{"of":[0,3]},"large":1e+300,"least":-9223372036854775808}"#;
    let source = json!({"node": "source", "name": "events"});
    // The rows as they are read: the payload alone shows them so.
    assert_eq!(shows("row", json!({"main": source})), want);
    // The key of a group, of each kind.
    let keys: Vec<Json> = ["list", "map", "large", "least"]
        .iter()
        .map(|name| json!([name, {"field": name}]))
        .collect();
    let group = json!({"main": {"node": "group", "input": source, "keys": keys,
        "aggs": [], "missing_key": "same"}});
    assert_eq!(shows("row", group), want);
}

/// What a `sequence` finds, where no fixture of the specification says it. Each
/// of these fails when its sentence of the definition is changed.
mod sequences {
    use super::*;

    /// A step that takes the events of its own name.
    fn step(name: &str) -> Json {
        json!({
            "name": name, "by": [],
            "input": {
                "node": "filter", "input": {"node": "source", "name": "events"},
                "where": {"test": {"field": "who"}, "op": "eq", "values": [{"const": name}],
                    "missing": false},
            },
        })
    }

    /// One that nothing may fill.
    fn forbidden(name: &str) -> Json {
        let mut of = step(name);
        of["forbid"] = json!(true);
        of
    }

    /// One with a row for each element of the events' `at`.
    fn expanded(name: &str) -> Json {
        let mut of = step(name);
        of["input"] = json!({"node": "expand", "input": of["input"], "columns": [["at", "at"]],
            "missing": "drop", "empty": "drop"});
        of
    }

    /// A module whose rows are those of a `sequence` in the order of a column.
    fn sequence(steps: &[Json], by: &str, options: &Json) -> Json {
        let mut of = json!({
            "node": "sequence", "steps": steps,
            "order": [{"by": {"field": by}, "dir": "asc", "missing": "first"}],
            "ties": "pick", "within": null, "missing_key": "drop", "pick": "every",
        });
        for (name, value) in options.as_object().unwrap() {
            of[name] = value.clone();
        }
        json!({
            "mir": "1.0", "language": "test", "profile": "test/1", "alert": null,
            "plans": {"main": of},
        })
    }

    /// An event at a minute after ten o'clock, whose `at` is this.
    fn event(id: &str, who: &str, minute: u32, at: &Json) -> Json {
        json!({"id": id, "source": "events", "time": format!("2026-01-01T10:{minute:02}:00Z"),
            "fields": {"who": who, "at": at}})
    }

    /// Whether these are the events and the columns of the rows, at eleven o'clock.
    fn gives(module: &Json, events: &[Json], want: &Json, pick: Picks) {
        let fixture = json!({"trace": {"now": "2026-01-01T11:00:00Z", "events": events}});
        let env = environment(&json!({}), &json!({}), pick);
        assert_eq!(wrong(module, &fixture, want, true, &env), None, "{module}");
    }

    /// "`pick`: the engine breaks each tie once", and nothing else: a row that
    /// is not tied stands where `order` puts it, also one of an event that has
    /// more than one, as after an `expand`.
    #[test]
    fn each_row_of_an_event_has_its_own_place() {
        let events = [
            event("e1", "a", 0, &json!([1, 5])),
            event("e2", "b", 0, &json!(3)),
        ];
        let found = |steps: [&str; 2], ties: &str, pick: &str| {
            let mut of = sequence(
                &steps.map(expanded),
                "at",
                &json!({"ties": ties, "pick": pick}),
            );
            let inner = of["plans"]["main"].take();
            of["plans"]["main"] = json!({"node": "map", "input": inner, "set": [],
                "keep": ["a.at", "b.at", "first", "last"]});
            of
        };
        // Of the rows at 1 and 5, only the one at 1 comes before the one at 3.
        let before = json!([{"events": ["e1", "e2"],
            "columns": {"a.at": 1, "b.at": 3, "first": 1, "last": 3}}]);
        let after = json!([{"events": ["e1", "e2"],
            "columns": {"a.at": 5, "b.at": 3, "first": 3, "last": 5}}]);
        for pick in [Picks::First, Picks::Last, Picks::Shuffled(3)] {
            gives(&found(["a", "b"], "pick", "every"), &events, &before, pick);
            gives(&found(["b", "a"], "pick", "every"), &events, &after, pick);
        }
        // `pending` reads one row of an event, the one the engine picks, at its place.
        for ties in ["apart", "pick"] {
            let pending = found(["b", "a"], ties, "pending");
            gives(&pending, &events, &json!([]), Picks::First);
            gives(&pending, &events, &after, Picks::Last);
        }
    }

    /// "None before the first row", and "which step they fill says nothing": `x`
    /// is before the row of the step next to it, and after the first.
    #[test]
    fn a_forbidden_end_is_beyond_the_first_or_the_last_row_in_order() {
        let options = json!({"in_order": false, "within": "1h", "edge": "stays", "settled": false});
        let events = [
            event("b", "b", 10, &json!(0)),
            event("x", "x", 15, &json!(0)),
            event("a", "a", 20, &json!(0)),
        ];
        let found = json!([{"events": ["a", "b"]}]);
        let steps = [forbidden("x"), step("a"), step("b")];
        gives(
            &sequence(&steps, "$time", &options),
            &events,
            &found,
            Picks::First,
        );
        let steps = [step("a"), step("b"), forbidden("x")];
        gives(
            &sequence(&steps, "$time", &options),
            &events,
            &found,
            Picks::First,
        );
    }

    /// "As the first step, none before the first row and within `within` of the
    /// last": five minutes from the first and thirteen from the last is not.
    #[test]
    fn a_forbidden_first_step_is_near_the_last_row() {
        let steps = [forbidden("x"), step("a"), step("b")];
        let options = json!({"within": "10m", "edge": "stays"});
        let events = |x: u32| {
            [
                event("x", "x", x, &json!(0)),
                event("a", "a", 5, &json!(0)),
                event("b", "b", 13, &json!(0)),
            ]
        };
        let module = sequence(&steps, "$time", &options);
        gives(
            &module,
            &events(0),
            &json!([{"events": ["a", "b"]}]),
            Picks::First,
        );
        gives(&module, &events(4), &json!([]), Picks::First);
    }

    /// "`true`: and `within` has passed since the first row at the end of the
    /// run's window": also when it just has, and not where it measures nothing.
    #[test]
    fn a_sequence_settles_when_its_time_has_passed() {
        let steps = [step("a"), forbidden("x")];
        let options = json!({"within": "1h", "edge": "stays", "settled": true});
        let found = json!([{"events": ["a"]}]);
        let timed = sequence(&steps, "$time", &options);
        gives(
            &timed,
            &[event("a", "a", 0, &json!(1))],
            &found,
            Picks::First,
        );
        gives(
            &timed,
            &[event("a", "a", 1, &json!(1))],
            &json!([]),
            Picks::First,
        );
        let numbered = sequence(&steps, "at", &options);
        gives(
            &numbered,
            &[event("a", "a", 0, &json!(1))],
            &json!([]),
            Picks::First,
        );
    }

    /// `reuse` lets one row fill several steps, and not two of those that
    /// `times` stands for.
    #[test]
    fn a_row_is_one_of_the_steps_alike() {
        let mut step = expanded("a");
        step["times"] = json!(2);
        let module = sequence(&[step], "at", &json!({"reuse": true}));
        let one = [event("a", "a", 0, &json!([1, 5]))];
        gives(&module, &one, &json!([]), Picks::First);
        let two = [event("a", "a", 0, &json!(1)), event("b", "a", 0, &json!(5))];
        gives(
            &module,
            &two,
            &json!([{"events": ["a", "b"]}]),
            Picks::First,
        );
    }

    /// "`one`: per key, one that the engine picks."
    #[test]
    fn one_is_the_one_the_engine_picks() {
        let module = sequence(&[step("a"), step("b")], "at", &json!({"pick": "one"}));
        let events = [
            event("a1", "a", 0, &json!(1)),
            event("a2", "a", 0, &json!(2)),
            event("b", "b", 0, &json!(3)),
        ];
        gives(
            &module,
            &events,
            &json!([{"events": ["a1", "b"]}]),
            Picks::First,
        );
        gives(
            &module,
            &events,
            &json!([{"events": ["a2", "b"]}]),
            Picks::Last,
        );
    }

    /// `pending` "reads rows once, in order", and tied ones as the engine
    /// breaks the tie.
    #[test]
    fn pending_reads_tied_rows_as_the_engine_breaks_the_tie() {
        let options = json!({"pick": "pending", "ties": "together"});
        let module = sequence(&[step("a"), step("b")], "at", &options);
        let events = [event("a", "a", 0, &json!(3)), event("b", "b", 0, &json!(3))];
        gives(
            &module,
            &events,
            &json!([{"events": ["a", "b"]}]),
            Picks::First,
        );
        gives(&module, &events, &json!([]), Picks::Last);
    }
}

/// What the aggregates of a node find, where no fixture of the specification
/// says it.
mod aggregates {
    use super::*;

    /// A module whose rows are the one group of all events.
    fn group(aggs: &Json) -> Json {
        json!({
            "mir": "1.0", "language": "test", "profile": "test/1", "alert": null,
            "plans": {"main": {"node": "group", "input": {"node": "source", "name": "events"},
                "keys": [], "aggs": aggs, "on_empty": "row"}},
        })
    }

    /// Three events at one time, whose `u` is 1, 2 and 3 and `v` ten times that.
    fn events() -> Vec<Json> {
        [1, 2, 3]
            .iter()
            .map(|u| {
                json!({"id": format!("e{u}"), "source": "events",
                    "time": "2026-01-01T10:00:00Z", "fields": {"u": u, "v": 10 * u}})
            })
            .collect()
    }

    /// What is wrong with the columns of that one row, in an environment.
    fn told_of(module: &Json, columns: &Json, env: &Environment) -> Option<String> {
        let fixture = json!({"trace": {"now": "2026-01-01T11:00:00Z", "events": events()}});
        let want = json!([{"events": ["e1", "e2", "e3"], "columns": columns}]);
        wrong(module, &fixture, &want, true, env)
    }

    fn gives(module: &Json, columns: &Json, pick: Picks) {
        let env = environment(&json!({}), &json!({}), pick);
        assert_eq!(told_of(module, columns, &env), None, "{module}");
    }

    /// "What the engine picks for `any`, `list` and `set` is an order of the
    /// values, for each aggregate on its own: two `any` of one node may give
    /// values of different rows." `Shuffled(3)` takes three values in the order
    /// first, third, second and two values the last first: of the rows that `b`
    /// reads, it gives the second, where `a` gives the first of all. A pick of
    /// one order of the rows for the node gives both the first.
    #[test]
    fn each_any_picks_among_its_own_values() {
        let below_three = json!({"test": {"field": "u"}, "op": "lt", "values": [{"const": 3}],
            "missing": false});
        let module = group(&json!([
            {"name": "a", "agg": "any", "of": {"field": "u"}},
            {"name": "b", "agg": "any", "of": {"field": "u"}, "where": below_three},
        ]));
        gives(&module, &json!({"a": 1, "b": 2}), Picks::Shuffled(3));
        gives(&module, &json!({"a": 1, "b": 1}), Picks::First);
        gives(&module, &json!({"a": 3, "b": 2}), Picks::Last);
    }

    /// "`first` and `last` with the same `order` and `where` read the same row",
    /// also among tied rows and when their `of` differs.
    #[test]
    fn first_and_last_read_the_same_tied_row() {
        let order = json!([{"by": {"field": "$time"}, "dir": "asc", "missing": "first"}]);
        let agg = |name: &str, agg: &str, of: &str| json!({"name": name, "agg": agg, "of": {"field": of}, "order": order});
        let module = group(&json!([
            agg("a", "first", "u"),
            agg("b", "first", "v"),
            agg("c", "last", "u"),
            agg("d", "last", "v"),
        ]));
        let found =
            |first: u32, last: u32| json!({"a": first, "b": 10 * first, "c": last, "d": 10 * last});
        gives(&module, &found(1, 3), Picks::First);
        gives(&module, &found(3, 1), Picks::Last);
        gives(&module, &found(1, 2), Picks::Shuffled(3));
    }

    /// An estimate that says `rank_within` gives the exact value where
    /// estimates are exact, and no answer where they are not.
    #[test]
    fn an_estimate_within_a_rank_is_exact_or_unanswered() {
        let module = group(
            &json!([{"name": "p", "agg": "percentile", "of": {"field": "u"},
            "p": 50, "method": "nearest", "estimate": {"rank_within": 10}}]),
        );
        let columns = json!({"p": 2});
        gives(&module, &columns, Picks::First);
        let mut env = environment(&json!({}), &json!({}), Picks::First);
        env.exact = false;
        assert_eq!(
            told_of(&module, &columns, &env),
            Some("lacks estimate".to_owned())
        );
    }
}
