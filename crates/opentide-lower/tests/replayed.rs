//! The clauses that were asked of Elasticsearch 9.5.6, asked of the modules that
//! `opentide_lower::exclusions::filtered` makes of them.
//!
//! `cases/elastic_exclusions.json` holds each measured index that a field of ECS,
//! or a field nobody knows, can stand for: its documents, and each clause that
//! deploy sends with the documents that it found, as bits in the order of the
//! documents, or `null` where the search failed. The answers are those measured:
//! where a module's certain answer is another, `DIFFERENT` says so. A module whose
//! boxes stand all on one side of its `not`s is certain of a document where it gives
//! the same answer with every box true and with every box false: so is a box that
//! only some documents reach checked.
#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::json::Json;
use opentide_lower::exclusions::{Entry, filtered};
use opentide_lower::kuery;
use opentide_mir::{Answers, Checked, Environment, Event, Picks, Trace, Value, evaluate, time};
use serde::Deserialize;
use serde_json::Value as Text;

#[derive(Deserialize)]
struct Measured {
    clauses: Vec<Text>,
    indices: Vec<Index>,
}

#[derive(Deserialize)]
struct Index {
    #[serde(rename = "index")]
    name: String,
    /// The field that stands for the index's `f`.
    field: String,
    /// Each document's id, and each of its values as JSON.
    docs: Vec<(String, BTreeMap<String, String>)>,
    /// A clause of `clauses`, and the documents it found.
    asked: Vec<(usize, Option<String>)>,
}

/// The certain answers that are not the measured ones: an index, how many of its
/// answers differ, the documents that a module excludes and Elasticsearch did
/// not, and those that Elasticsearch found and a module keeps.
const DIFFERENT: &[(&str, usize, &str, &str)] = &[
    // A document's value is of another kind than the field's mapping, and
    // Elasticsearch reads it as the mapping says: a text as a boolean or a
    // number, a number or a boolean as a text.
    ("boolean", 8, "", "s_empty s_false s_true"),
    ("keyword", 23, "", "booltrue float22 int22"),
    ("wildcard", 23, "", "booltrue float22 int22"),
    ("past_keyword", 2, "", "n2p63 numax"),
    ("past_wildcard", 2, "", "n2p63 numax"),
    ("past_match_only_text", 2, "", "n2p63 numax"),
    // The index holds something else than the document, which is what the
    // module compares: a number rounded or cut, the sign of a zero, no text
    // past `ignore_above`.
    ("n_double", 12, "-0.0 0 0.0", "string22"),
    ("n_float", 14, "-0.0 0 0.0", "0.1000000001 string22"),
    ("n_long", 13, "22.5", "22.5 string22 string22.9"),
    ("whole_double", 4, "mzero zero", ""),
    ("whole_float", 4, "mzero zero", ""),
    ("whole_long", 10, "onehalf", "onehalf"),
    ("ignore_above", 4, "both long", ""),
    // A number of four digits in a `date` field is read as a year.
    ("whole_date", 1, "thousand", ""),
    // -9223372036854775809, a JSON number past 64 bits, is read as a double
    // here and as written by Elasticsearch; the other documents hold numbers.
    ("whole_keyword", 11, "k13", "n00 n01 n02 n04 n05"),
];

/// What differs in one index.
#[derive(Debug, Default, PartialEq)]
struct Differs {
    answers: usize,
    more: BTreeSet<String>,
    fewer: BTreeSet<String>,
}

/// A clause as it was sent, of the field of an index.
fn clause(of: &Text, field: &str) -> String {
    let kind = of[0].as_str().unwrap();
    if kind == "f" || kind == "s" {
        let all: Vec<String> = of[1]
            .as_array()
            .unwrap()
            .iter()
            .map(|one| clause(one, field))
            .collect();
        let all = all.join(",");
        return if kind == "f" {
            format!(r#"{{"bool":{{"filter":[{all}]}}}}"#)
        } else {
            format!(r#"{{"bool":{{"should":[{all}],"minimum_should_match":1}}}}"#)
        };
    }
    let name = match of[1].as_str().unwrap() {
        "f" => field,
        other => other,
    };
    let kind = if kind == "t" { "term" } else { "wildcard" };
    let ignored = of
        .get(3)
        .map(|is| format!(r#","case_insensitive":{is}"#))
        .unwrap_or_default();
    format!(
        r#"{{"{kind}":{{{}:{{"value":{}{ignored}}}}}}}"#,
        Text::from(name),
        of[2].as_str().unwrap()
    )
}

/// A value of a document as an event has it; a date as a time.
#[expect(
    clippy::cast_possible_truncation,
    reason = "a float below 9e12 milliseconds is an i64 of nanoseconds"
)]
fn value(of: &Text, date: bool) -> Value {
    match of {
        Text::Null => Value::Missing,
        Text::Bool(is) => Value::Bool(*is),
        // Milliseconds since 1970, as a module's time counts nanoseconds.
        Text::Number(n) if date => n
            .as_i64()
            .and_then(|ms| ms.checked_mul(1_000_000))
            .or_else(|| {
                n.as_f64()
                    .filter(|ms| ms.abs() < 9e12)
                    .map(|ms| (ms * 1e6) as i64)
            })
            .map_or(Value::Missing, Value::Time),
        Text::Number(n) => n
            .as_i64()
            .map_or_else(|| Value::Real(n.as_f64().unwrap().to_bits()), Value::Int),
        Text::String(text) if date => time(text)
            .or_else(|| time(&format!("{text}T00:00:00Z")))
            .map_or_else(|| Value::Str(text.clone()), Value::Time),
        Text::String(text) => Value::Str(text.clone()),
        Text::Array(all) => Value::List(all.iter().map(|one| value(one, date)).collect()),
        Text::Object(members) => Value::Map(
            members
                .iter()
                .collect::<BTreeMap<_, _>>()
                .into_iter()
                .map(|(name, one)| (name.clone(), value(one, date)))
                .collect(),
        ),
    }
}

fn trace(index: &Index) -> Trace {
    let date = index.field.ends_with("timestamp");
    let at = time("2026-01-01T00:00:00Z").unwrap();
    let events = index
        .docs
        .iter()
        .map(|(id, doc)| {
            let mut fields =
                BTreeMap::from([("event.code".to_owned(), Value::Str("1".to_owned()))]);
            for (name, one) in doc {
                let name = if name == "f" { &index.field } else { name };
                let one = serde_json::from_str(one).unwrap();
                fields.insert(name.clone(), value(&one, date && name == &index.field));
            }
            Event {
                id: id.clone(),
                source: "logs-*".to_owned(),
                time: at,
                arrived: at,
                fields: fields.into_iter().collect(),
            }
        })
        .collect();
    Trace {
        times: vec![time("2026-01-02T00:00:00Z").unwrap()],
        events,
    }
}

/// Whether a part of a module has a node with this member.
fn has(part: &Text, member: &str) -> bool {
    match part {
        Text::Object(members) => {
            members.contains_key(member) || members.values().any(|one| has(one, member))
        }
        Text::Array(all) => all.iter().any(|one| has(one, member)),
        _ => false,
    }
}

/// The name of each box of a part of a module, and whether a `not` or a negated
/// test turns it, as often as not.
fn boxes(part: &Text, turned: bool, out: &mut Vec<(String, bool)>) {
    match part {
        Text::Object(members) => {
            if let Some(Text::String(name)) = members.get("box") {
                out.push((name.clone(), turned));
            }
            let negated = members.get("negated") == Some(&Text::Bool(true));
            for (key, one) in members {
                boxes(one, turned ^ (key == "not") ^ negated, out);
            }
        }
        Text::Array(all) => {
            for one in all {
                boxes(one, turned, out);
            }
        }
        _ => {}
    }
}

/// The documents that a module takes away, with each of these boxes answered so.
fn taken(made: &Checked, events: &Trace, names: &[String], is: bool) -> BTreeSet<String> {
    let environment = Environment {
        references: Vec::new(),
        boxes: names
            .iter()
            .map(|name| {
                let answers = Answers {
                    cases: Vec::new(),
                    otherwise: Some(Value::Bool(is)),
                };
                (name.clone(), answers)
            })
            .collect(),
        open: Vec::new(),
        pick: Some(Picks::First),
        exact: true,
        budget: None,
    };
    let alerts = evaluate(made, events, &environment)
        .unwrap_or_else(|_| panic!("the evaluator lacks something"));
    let kept: BTreeSet<String> = alerts
        .iter()
        .flat_map(|alert| &alert.rows)
        .flat_map(|row| row.behind.names())
        .collect();
    events
        .events
        .iter()
        .map(|event| event.id.clone())
        .filter(|id| !kept.contains(id))
        .collect()
}

#[test]
fn a_certain_answer_is_the_measured_one() {
    let measured: Measured =
        serde_json::from_str(include_str!("cases/elastic_exclusions.json")).unwrap();
    // Clauses that are certain, certain of some documents, boxed and open, and the
    // documents that were compared.
    let (mut certain, mut partly, mut boxed, mut open, mut compared) = (0, 0, 0, 0, 0);
    let mut differ: BTreeMap<String, Differs> = BTreeMap::new();
    for index in &measured.indices {
        let events = trace(index);
        for (asked, found) in &index.asked {
            let sent = clause(&measured.clauses[*asked], &index.field);
            let context = kuery::Context {
                indices: &["logs-*"],
                ..Default::default()
            };
            let lowered = kuery::lower("event.code: 1", context).unwrap();
            let entry = Entry {
                name: "x".to_owned(),
                home: "rule".to_owned(),
            };
            let json = Json::parse(&sent).unwrap();
            let made = filtered(lowered, &[(entry, json)], &["logs-*"])
                .unwrap_or_else(|why| panic!("{sent}: {why}"));
            let module: Text = serde_json::from_str(&made.module.write()).unwrap();
            if has(&module, "open") {
                open += 1;
                continue;
            }
            let mut asked = Vec::new();
            boxes(&module, false, &mut asked);
            if asked.iter().any(|&(_, turned)| turned != asked[0].1) {
                boxed += 1;
                continue;
            }
            let names: Vec<String> = asked.iter().map(|(name, _)| name.clone()).collect();
            let (yes, no) = (
                taken(&made.module, &events, &names, true),
                taken(&made.module, &events, &names, false),
            );
            // Only the documents whose answer no box changes are certain.
            let sure: BTreeSet<&String> = index
                .docs
                .iter()
                .map(|(id, _)| id)
                .filter(|&id| yes.contains(id) == no.contains(id))
                .collect();
            // A search that failed has no answer: a box may stand for the failure, and
            // no certain answer is it.
            if sure.is_empty() || found.is_none() && !asked.is_empty() {
                boxed += 1;
                continue;
            } else if sure.len() == index.docs.len() {
                certain += 1;
            } else {
                partly += 1;
            }
            compared += sure.len();
            let gives: Vec<&String> = index
                .docs
                .iter()
                .map(|(id, _)| id)
                .filter(|&id| sure.contains(id) && yes.contains(id))
                .collect();
            let measured: Option<Vec<&String>> = found.as_ref().map(|bits| {
                let bits = u128::from_str_radix(bits, 16).unwrap();
                index
                    .docs
                    .iter()
                    .enumerate()
                    .filter(|(n, (id, _))| bits >> n & 1 == 1 && sure.contains(id))
                    .map(|(_, (id, _))| id)
                    .collect()
            });
            // A search that failed has no answer, so no certain one is it.
            let measured = measured.unwrap_or_else(|| panic!("{}: {sent} failed", index.name));
            if measured != gives {
                let at = differ.entry(index.name.clone()).or_default();
                at.answers += 1;
                let only = |these: &[&String], those: &[&String]| -> Vec<String> {
                    these
                        .iter()
                        .filter(|id| !those.contains(id))
                        .map(|id| (*id).clone())
                        .collect()
                };
                at.more.extend(only(&gives, &measured));
                at.fewer.extend(only(&measured, &gives));
            }
        }
    }
    let names = |ids: &str| ids.split_whitespace().map(str::to_owned).collect();
    let known: BTreeMap<String, Differs> = DIFFERENT
        .iter()
        .map(|&(index, answers, more, fewer)| {
            let differs = Differs {
                answers,
                more: names(more),
                fewer: names(fewer),
            };
            (index.to_owned(), differs)
        })
        .collect();
    assert_eq!(differ, known);
    assert_eq!(
        (certain, partly, boxed, open, compared),
        (1858, 144, 772, 602, 35741)
    );
}
