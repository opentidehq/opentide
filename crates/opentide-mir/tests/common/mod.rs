//! A trace and an environment as their files write them (specs/mir.md, "JSON
//! form"), read into the types of `evaluate`.

#![expect(
    clippy::unwrap_used,
    reason = "a file that does not load fails the test"
)]

use std::collections::BTreeMap;

use opentide_mir::{
    Answer, Answers, Environment, Event, Picks, Row, Trace, Value, duration, network, time,
};
use serde_json::Value as Json;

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

pub fn trace(of: &Json) -> Trace {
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

pub fn environment(of: &Json, open: &Json, pick: Picks) -> Environment {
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
