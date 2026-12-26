//! What the modules of the specification's fixtures give. The proof says that
//! [`evaluate`] gives what the formal definition does; these say that the
//! definition means what the specification does.
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    reason = "a fixture that does not load fails the test"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use opentide_mir::{
    Answer, Answers, Environment, Event, Kernel, Lacks, Picks, RaisedAlert, Row, Trace, Value,
    as_text, duration, evaluate, network, read, time,
};
use serde_json::{Value as Json, json};

/// A value of a trace or an environment: "`{\"type\": \"time\", \"value\": …}`
/// is a value of a type JSON does not have".
fn value(of: &Json) -> Value {
    match of {
        Json::Null => Value::Missing,
        Json::Bool(b) => Value::Bool(*b),
        Json::Number(n) => n
            .as_i64()
            .map_or_else(|| Value::Real(n.as_f64().unwrap().to_bits()), Value::Int),
        Json::String(s) => Value::Str(s.clone()),
        Json::Array(all) => Value::List(all.iter().map(value).collect()),
        Json::Object(members) if members.len() == 2 && of["type"].is_string() => {
            let text = of["value"].as_str().unwrap_or_default();
            match of["type"].as_str().unwrap() {
                "time" => Value::Time(time(text).unwrap()),
                "duration" => Value::Duration(duration(text).unwrap()),
                "ip" => {
                    let of = network(text).unwrap();
                    Value::Ip(of.six, of.number)
                }
                "real" => Value::Real(of["value"].as_f64().unwrap().to_bits()),
                kind => panic!("a value of type {kind}"),
            }
        }
        Json::Object(_) => Value::Map(row(of)),
    }
}

/// Columns, in ascending order of their names.
fn row(of: &Json) -> Row {
    let sorted: BTreeMap<&String, &Json> = of.as_object().into_iter().flatten().collect();
    sorted
        .into_iter()
        .map(|(name, v)| (name.clone(), value(v)))
        .collect()
}

fn values(of: &Json) -> Vec<Value> {
    of.as_array().unwrap().iter().map(value).collect()
}

fn trace(of: &Json) -> Trace {
    let at = |v: &Json| time(v.as_str().unwrap()).unwrap();
    let event = |e: &Json| Event {
        id: e["id"].as_str().unwrap().to_owned(),
        source: e["source"].as_str().unwrap().to_owned(),
        time: at(&e["time"]),
        arrived: at(e.get("arrived").unwrap_or(&e["time"])),
        fields: row(&e["fields"]),
    };
    let now = at(&of["now"]);
    // "A trace may name several `runs`", none of them later than its `now`.
    let times = match of.get("runs") {
        Some(runs) => runs.as_array().unwrap().iter().map(at).collect(),
        None => vec![now],
    };
    Trace {
        times: times.into_iter().filter(|t| *t <= now).collect(),
        events: of["events"].as_array().unwrap().iter().map(event).collect(),
    }
}

/// The members of an object that may not be there.
fn members<T>(of: &Json, each: impl Fn(&Json) -> T) -> Vec<(String, T)> {
    of.as_object()
        .into_iter()
        .flatten()
        .map(|(name, v)| (name.clone(), each(v)))
        .collect()
}

fn environment(of: &Json, open: &Json, pick: Picks) -> Environment {
    let answer = |v: &Json| match v.as_u64() {
        Some(n) => Answer::Nth(n),
        None => Answer::Is(value(&v["value"])),
    };
    let mut answers = members(open, answer);
    answers.extend(members(&of["open"], answer));
    Environment {
        references: members(&of["references"], |rows| {
            rows.as_array().unwrap().iter().map(row).collect()
        }),
        boxes: members(&of["boxes"], |b| Answers {
            cases: b["cases"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|c| (values(&c["args"]), value(&c["gives"])))
                .collect(),
            otherwise: b.get("else").map(value),
        }),
        open: answers,
        pick: Some(pick),
        exact: true,
        budget: None,
    }
}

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
