//! A trace and an environment as their files write them (specs/mir.md, "JSON
//! form"), read into the types of `evaluate`.

#![expect(
    clippy::unwrap_used,
    reason = "a file that does not load fails the test"
)]

use std::collections::BTreeMap;

use opentide_mir::{
    Answer, Answers, Environment, Event, Picks, Row, Trace, Value, duration, network, read, time,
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

/// Where the open `any`s of a module stand, as JSON pointers.
fn any_places(of: &Json, at: &str, found: &mut Vec<String>) {
    match of {
        Json::Object(members) => {
            if members.get("open").is_some_and(|open| open == "any") {
                found.push(at.to_owned());
                return;
            }
            for (name, v) in members {
                let name = name.replace('~', "~0").replace('/', "~1");
                any_places(v, &format!("{at}/{name}"), found);
            }
        }
        Json::Array(all) => {
            for (i, v) in all.iter().enumerate() {
                any_places(v, &format!("{at}/{i}"), found);
            }
        }
        _ => {}
    }
}

/// A value with each whole number that fits no `int` as the real that it is.
fn reals(of: &Json) -> Json {
    match of {
        Json::Number(n) if !n.is_i64() && !n.is_f64() => json!(n.as_f64().unwrap()),
        Json::Array(all) => all.iter().map(reals).collect(),
        Json::Object(all) => all.iter().map(|(k, v)| (k.clone(), reals(v))).collect(),
        other => other.clone(),
    }
}

/// The module with the value of each open `any` in its place (specs/mir.md,
/// "Open values"): what `open` answers, else `own`, else its `example`, "written
/// as the key writes it". One with neither stays as it is.
///
/// # Errors
///
/// The `id` of an open value whose answer the module does not take where it
/// stands.
pub fn answered(module: &Json, open: &Json, own: &Json) -> Result<Json, String> {
    let mut places = Vec::new();
    any_places(module, "", &mut places);
    let mut module = module.clone();
    for at in places {
        let part = module.pointer(&at).unwrap();
        let id = part["id"].as_str().unwrap().to_owned();
        let answer = open.get(&id).or_else(|| own.get(&id)).cloned();
        let example = || part.get("example").map(|v| json!({"value": v}));
        let Some(answer) = answer.or_else(example) else {
            continue;
        };
        // "`{\"value\": v}` for `any`".
        let value = answer
            .as_object()
            .filter(|all| all.len() == 1)
            .and_then(|all| all.get("value"));
        let Some(value) = value.map(reals) else {
            return Err(id);
        };
        let with = |written: Json| {
            let mut other = module.clone();
            *other.pointer_mut(&at).unwrap() = written;
            read(&other.to_string()).is_ok().then_some(other)
        };
        let written = if with(json!({"const": null})).is_none() {
            // No term stands there: what the module would have.
            let open = |all: &serde_json::Map<String, Json>| {
                all.contains_key("open") || all.contains_key("value")
            };
            if value.as_object().is_some_and(open) {
                return Err(id);
            }
            value
        } else if value.as_object().is_some_and(|all| all.len() == 2) && value["type"].is_string() {
            json!({"const": value["value"], "type": value["type"]})
        } else {
            json!({"const": value})
        };
        module = with(written).ok_or(id)?;
    }
    Ok(module)
}
