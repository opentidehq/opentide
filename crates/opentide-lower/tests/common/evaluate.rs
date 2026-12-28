//! The cases on the proved evaluator, `opentide_mir::evaluate`, held to what
//! the reference is held to by `run_cases.py`: the same environments and the
//! same comparison. A case that the evaluator can't answer yet is counted by
//! the name of what it lacks, and the reference still runs it.
//!
//! The values of a trace and an environment are read as
//! `opentide-mir/tests/evaluated.rs` reads them.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use opentide_mir::{
    Answer, Answers, Environment, Event, Lacks, Picks, RaisedAlert, Row, Trace, Value, as_text,
    duration, evaluate, network, read, time,
};
use serde_json::{Map, Value as Json, json};

use super::{Case, as_run, trace};

/// The cases whose group keys the specification shows as an `int` where they are
/// whole, and the proved evaluator still shows as the `real` (group D of #4928).
/// A case here that no longer differs fails, so that this goes with the fix.
const SHOWN_AS_READ: [&str; 2] = [
    "FROM t | STATS c=COUNT(*) BY b=BUCKET(n, 5) | SORT b",
    "FROM rv | STATS x=BUCKET( n2 , 5 )+2 BY b=bucket(n2,5) | SORT b",
];

/// How many cases ran on both evaluators, and what the others lack.
#[derive(Debug, Default)]
pub struct Tally {
    both: usize,
    reference_only: usize,
    /// Cases by the name of what they lack. A case that lacks two things is
    /// counted under each.
    lacks: BTreeMap<String, usize>,
}

impl Tally {
    /// The counts as a snapshot holds them.
    pub fn table(&self) -> String {
        let mut table = format!(
            "{} cases: {} ran on both evaluators, {} on the reference only\n",
            self.both + self.reference_only,
            self.both,
            self.reference_only
        );
        for (name, count) in &self.lacks {
            writeln!(table, "{count:>6}  {name}").unwrap();
        }
        table
    }
}

/// What is wrong with some cases on the proved evaluator, and what ran, four
/// parts of them at once.
pub fn run(cases: &[(&Case, Json)]) -> (Vec<String>, Tally) {
    let parts: Vec<(Vec<String>, Tally)> = std::thread::scope(|scope| {
        let parts: Vec<_> = cases
            .chunks(cases.len().div_ceil(4).max(1))
            .map(|part| scope.spawn(|| run_part(part)))
            .collect();
        parts.into_iter().map(|part| part.join().unwrap()).collect()
    });
    let mut wrong = Vec::new();
    let mut all = Tally::default();
    for (said, tally) in parts {
        wrong.extend(said);
        all.both += tally.both;
        all.reference_only += tally.reference_only;
        for (name, count) in tally.lacks {
            *all.lacks.entry(name).or_default() += count;
        }
    }
    (wrong, all)
}

fn run_part(cases: &[(&Case, Json)]) -> (Vec<String>, Tally) {
    let mut wrong = Vec::new();
    let mut tally = Tally::default();
    for (case, module) in cases {
        let mut said = Vec::new();
        let lacked = one(case, &as_run(case, module), &mut said);
        wrong.extend(
            said.into_iter()
                .map(|what| format!("{}: the proved evaluator: {what}", case.name)),
        );
        if lacked.is_empty() {
            tally.both += 1;
        } else {
            tally.reference_only += 1;
            for name in lacked {
                *tally.lacks.entry(name).or_default() += 1;
            }
        }
    }
    (wrong, tally)
}

/// Runs a case in every environment, says what is wrong, and returns what the
/// evaluator lacks for it.
fn one(case: &Case, module: &Json, wrong: &mut Vec<String>) -> BTreeSet<String> {
    let mut lacked = BTreeSet::new();
    // An alert of its own may hold rows back or join them. The one that `cases`
    // makes of a `window` raises each row as it is.
    if !module["alert"].is_null() && case.window.is_none() {
        wrong.push("its module has an alert, and the rows of one are not read here".to_owned());
        return lacked;
    }
    let log = trace(case);
    let checked = match read(&module.to_string()) {
        Ok(checked) => checked,
        Err(problems) => {
            wrong.push(format!("its module is none: {problems:?}"));
            return lacked;
        }
    };
    let trace = traced(&log);
    let environments = environments(module, &case.environment, wrong);
    if environments.is_empty() {
        wrong.push("it ran in no environment".to_owned());
    }
    let mut needed = false;
    let before = wrong.len();
    for open in environments {
        let said = if open.is_empty() {
            String::new()
        } else {
            format!("with {}: ", json!(open))
        };
        match evaluate(&checked, &trace, &environment(&case.environment, &open)) {
            // What `check` accepts is a module.
            Err(Lacks::Module) => wrong.push(format!("{said}it takes this for no module")),
            Err(what) => {
                lacked.insert(lacks(&what));
            }
            Ok(alerts) => match differs(case, &alerts) {
                Ok(by_allowance) => needed |= by_allowance,
                Err(what) => wrong.push(format!("{said}{what}")),
            },
        }
    }
    let allowed = case.last_digits || SHOWN_AS_READ.contains(&case.name.as_str());
    if allowed && !needed && lacked.is_empty() && wrong.len() == before {
        wrong.push("it needs no `last_digits` or `SHOWN_AS_READ` any more".to_owned());
    }
    lacked
}

/// The open values of each choice that the case does not answer, with its own
/// answers, as the reference's `environments` makes them: the example of an
/// open value that has one, else each candidate, and none where `any` candidate
/// will do.
fn environments(
    module: &Json,
    given: &BTreeMap<String, Json>,
    wrong: &mut Vec<String>,
) -> Vec<Map<String, Json>> {
    let answered = given
        .get("open")
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    let mut unanswered = BTreeMap::new();
    choices(module, &answered, &mut unanswered, wrong);
    let mut all = vec![answered];
    for (id, choices) in unanswered {
        if choices.is_empty() {
            continue;
        }
        all = all
            .iter()
            .flat_map(|open| {
                choices.iter().map(|choice| {
                    let mut open = open.clone();
                    open.insert(id.clone(), choice.clone());
                    open
                })
            })
            .collect();
    }
    all
}

/// The choices of every open value under a part of a module, but those the case
/// answers.
fn choices(
    part: &Json,
    answered: &Map<String, Json>,
    into: &mut BTreeMap<String, Vec<Json>>,
    wrong: &mut Vec<String>,
) {
    match part {
        Json::Object(members) => {
            if let (Some(open), Some(Json::String(id))) = (members.get("open"), members.get("id"))
                && !answered.contains_key(id)
            {
                let found: Vec<Json> = match (members.get("example"), open) {
                    (Some(example), _) => vec![json!({ "value": example })],
                    (None, Json::Array(all)) => (0..all.len()).map(Json::from).collect(),
                    (None, _) => Vec::new(),
                };
                // The reference keeps the last of an `id`, in the order of the
                // text, which is not the order here.
                if into.get(id).is_some_and(|before| *before != found) {
                    wrong.push(format!("the open value `{id}` has two sets of choices"));
                }
                into.insert(id.clone(), found);
            }
            for (name, item) in members {
                if name != "const" {
                    choices(item, answered, into, wrong);
                }
            }
        }
        Json::Array(items) => {
            for item in items {
                choices(item, answered, into, wrong);
            }
        }
        _ => {}
    }
}

/// A value of a trace or an environment: "`{\"type\": \"time\", \"value\": …}`
/// is a value of a type JSON does not have".
fn value(of: &Json) -> Value {
    match of {
        Json::Null => Value::Missing,
        Json::Bool(b) => Value::Bool(*b),
        // "A whole number that does not fit an `int` is a `real`."
        Json::Number(n) => n
            .as_i64()
            .map_or_else(|| Value::Real(n.as_f64().unwrap().to_bits()), Value::Int),
        Json::String(s) => Value::Str(s.clone()),
        Json::Array(all) => Value::List(all.iter().map(value).collect()),
        Json::Object(members)
            if members.len() == 2 && of["type"].is_string() && members.contains_key("value") =>
        {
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

fn traced(of: &Json) -> Trace {
    let at = |v: &Json| time(v.as_str().unwrap()).unwrap();
    let event = |e: &Json| Event {
        id: e["id"].as_str().unwrap().to_owned(),
        source: e["source"].as_str().unwrap().to_owned(),
        time: at(&e["time"]),
        arrived: at(e.get("arrived").unwrap_or(&e["time"])),
        fields: row(&e["fields"]),
    };
    Trace {
        times: vec![at(&of["now"])],
        events: of["events"].as_array().unwrap().iter().map(event).collect(),
    }
}

/// The members of an object that may not be there.
fn members<T>(of: Option<&Json>, each: impl Fn(&Json) -> T) -> Vec<(String, T)> {
    of.and_then(Json::as_object)
        .into_iter()
        .flatten()
        .map(|(name, v)| (name.clone(), each(v)))
        .collect()
}

fn environment(given: &BTreeMap<String, Json>, open: &Map<String, Json>) -> Environment {
    let values = |of: &Json| of.as_array().unwrap().iter().map(value).collect();
    Environment {
        references: members(given.get("references"), |rows| {
            rows.as_array().unwrap().iter().map(row).collect()
        }),
        boxes: members(given.get("boxes"), |b| Answers {
            cases: b["cases"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|c| (values(&c["args"]), value(&c["gives"])))
                .collect(),
            otherwise: b.get("else").map(value),
        }),
        open: open
            .iter()
            .map(|(id, v)| {
                let answer = v
                    .as_u64()
                    .map_or_else(|| Answer::Is(value(&v["value"])), Answer::Nth);
                (id.clone(), answer)
            })
            .collect(),
        // The reference takes the first where the case says nothing.
        pick: Some(match given.get("pick").map(|p| p.as_str()) {
            None | Some(Some("first")) => Picks::First,
            Some(Some("last")) => Picks::Last,
            Some(pick) => panic!("a case picks {pick:?}"),
        }),
        exact: true,
        budget: None,
    }
}

/// A value as the reference shows it: what is missing in a list or a map stays.
fn shown(of: &Value) -> Json {
    match of {
        Value::Missing => Json::Null,
        Value::Bool(b) => json!(b),
        Value::Int(n) => json!(n),
        Value::Real(bits) => {
            let real = f64::from_bits(*bits);
            // JSON would write this as `null`, which no case can tell from nothing.
            assert!(real.is_finite(), "a real of a row is {real}");
            json!(real)
        }
        Value::Str(s) => json!(s),
        Value::List(all) => all.iter().map(shown).collect(),
        Value::Map(r) => Json::Object(r.iter().map(|(k, v)| (k.clone(), shown(v))).collect()),
        Value::Time(_) | Value::Duration(_) | Value::Ip(..) => json!(as_text(of)),
    }
}

/// A list of one value is that value.
fn one_value(of: &Value) -> &Value {
    match of {
        Value::List(all) if all.len() == 1 => one_value(&all[0]),
        _ => of,
    }
}

/// A row's columns: those that are there.
fn columns(of: &Row) -> Json {
    Json::Object(
        of.iter()
            .filter(|(_, v)| !matches!(v, Value::Missing))
            .map(|(name, v)| (name.clone(), shown(one_value(v))))
            .collect(),
    )
}

/// The rows with the lists of these columns sorted: their vendor promises no
/// order.
fn without_order(rows: &[Json], names: &[String]) -> Vec<Json> {
    let mut rows = rows.to_vec();
    for row in &mut rows {
        for name in names {
            if let Some(Json::Array(all)) = row.get_mut(name) {
                all.sort_by_key(Json::to_string);
            }
        }
    }
    rows
}

/// How the alerts of a case's run differ from what it says, or else whether they
/// are alike only by what the case is allowed: `last_digits`, [`SHOWN_AS_READ`].
fn differs(case: &Case, alerts: &[RaisedAlert]) -> Result<bool, String> {
    // A run that fails raises no alert, and one that does not raises one, with
    // or without rows.
    let stopped = alerts.is_empty();
    if case.stops {
        assert!(
            case.window.is_none(),
            "{}: with a `window`, a run without rows raises no alert either",
            case.name
        );
        return if stopped {
            Ok(false)
        } else {
            Err("the run was to fail, and did not".to_owned())
        };
    }
    // An alert for each row: a run without rows raises none either, so such a
    // case has rows to miss.
    if case.window.is_some() {
        assert!(
            case.rows.as_ref().is_some_and(|rows| !rows.is_empty()),
            "{}: a case with a `window` has rows",
            case.name
        );
    } else if stopped {
        return Err("the run stopped".to_owned());
    }
    let rows = alerts.iter().flat_map(|alert| &alert.rows);
    let (gives, says): (Vec<Json>, Vec<Json>) = if let Some(ids) = &case.ids {
        let behind = rows.map(|row| {
            let ids: BTreeSet<String> = row.behind.names().into_iter().collect();
            json!(ids)
        });
        (behind.collect(), ids.iter().map(|id| json!([id])).collect())
    } else {
        let gives: Vec<Json> = rows.map(|row| columns(&row.row)).collect();
        let says = case.rows.as_deref().unwrap_or_default();
        (
            without_order(&gives, &case.any_order),
            without_order(says, &case.any_order),
        )
    };
    let sorted = |mut of: Vec<Json>| {
        of.sort_by_cached_key(Json::to_string);
        Json::Array(of)
    };
    let (gives, says) = (sorted(gives), sorted(says.iter().map(said).collect()));
    let allowed = if SHOWN_AS_READ.contains(&case.name.as_str()) {
        whole_as_int(&gives)
    } else {
        gives.clone()
    };
    if alike(&allowed, &says, case.last_digits) {
        Ok(!alike(&gives, &says, false))
    } else {
        Err(format!("gives {gives}, and the case says {says}"))
    }
}

/// What a case says, where a whole number that no 64-bit signed `int` holds is a
/// `real` (specs/mir.md).
fn said(of: &Json) -> Json {
    match of {
        Json::Number(n) if n.is_u64() && !n.is_i64() => json!(n.as_f64()),
        Json::Array(all) => all.iter().map(said).collect(),
        Json::Object(members) => members
            .iter()
            .map(|(name, v)| (name.clone(), said(v)))
            .collect::<Map<_, _>>()
            .into(),
        _ => of.clone(),
    }
}

/// A row's value with each whole `real` as the `int` ([`SHOWN_AS_READ`]).
fn whole_as_int(of: &Json) -> Json {
    match of {
        Json::Number(n) if n.is_f64() => {
            let text = of.to_string();
            let int = text.strip_suffix(".0").and_then(|t| t.parse::<i64>().ok());
            int.map_or_else(|| of.clone(), Json::from)
        }
        Json::Array(all) => all.iter().map(whole_as_int).collect(),
        Json::Object(members) => members
            .iter()
            .map(|(name, v)| (name.clone(), whole_as_int(v)))
            .collect::<Map<_, _>>()
            .into(),
        _ => of.clone(),
    }
}

/// Whether two values have the same JSON text. `last_digits` lets two fractions
/// differ in theirs.
fn alike(gives: &Json, says: &Json, last_digits: bool) -> bool {
    match (gives, says) {
        (Json::Array(gives), Json::Array(says)) => {
            gives.len() == says.len()
                && gives
                    .iter()
                    .zip(says)
                    .all(|(a, b)| alike(a, b, last_digits))
        }
        (Json::Object(gives), Json::Object(says)) => {
            gives.len() == says.len()
                && gives
                    .iter()
                    .all(|(name, a)| says.get(name).is_some_and(|b| alike(a, b, last_digits)))
        }
        (Json::Number(a), Json::Number(b)) if last_digits && a.is_f64() && b.is_f64() => {
            let (a, b) = (a.as_f64().unwrap(), b.as_f64().unwrap());
            (a - b).abs() <= 1e-15 * a.abs().max(b.abs())
        }
        _ => gives.to_string().eq(&says.to_string()),
    }
}

/// The name of what an evaluation lacks.
fn lacks(of: &Lacks) -> String {
    match of {
        // An open value of a field is counted with the row it is of.
        Lacks::Open(id) => format!("open {}", row_of(id)),
        Lacks::Fit(id) => format!("fit {}", row_of(id)),
        Lacks::Order(id) => format!("order {}", row_of(id)),
        Lacks::Box(name) => format!("box {name}"),
        Lacks::Reference(name) => format!("reference {name}"),
        Lacks::Pick => "pick".to_owned(),
        Lacks::Estimate => "estimate".to_owned(),
        Lacks::Function(kernel) => format!("function {kernel:?}"),
        Lacks::Depth => "depth".to_owned(),
        Lacks::Budget => "budget".to_owned(),
        Lacks::Range => "range".to_owned(),
        Lacks::Module => "module".to_owned(),
        Lacks::Zone(_) => "zone".to_owned(),
        Lacks::Pattern(_) => "pattern".to_owned(),
    }
}

fn row_of(id: &str) -> String {
    id.splitn(3, ':').take(2).collect::<Vec<_>>().join(":")
}
