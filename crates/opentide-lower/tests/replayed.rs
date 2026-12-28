//! The clauses that were asked of Elasticsearch 9.5.6, asked of the modules that
//! `opentide_lower::exclusions::filtered` makes of them.
//!
//! `cases/elastic_exclusions.json` holds each measured index that a field of ECS,
//! or a field nobody knows, can stand for: its documents, and each clause that
//! deploy sends with the documents that it found, as bits in the order of the
//! documents, or `null` where the search failed. The answers are those measured:
//! where a module's certain answer is another, `DIFFERENT` says so.
#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::json::Json;
use opentide_lower::exclusions::{Entry, filtered};
use opentide_lower::kuery;
use opentide_mir::{Environment, Event, Picks, Trace, Value, evaluate, time};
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
    // An IPv4 address that the document writes as IPv6 is the IPv4 one to
    // Elasticsearch.
    ("ip", 7, "", "mapped"),
    // The words of a text: the analyzer lowers letter by letter where a module
    // folds case, a module's regular expression takes only ASCII letters for
    // those of a word, and a word past 255 characters is several tokens.
    (
        "t_match_only_text",
        13,
        "long_s",
        "cap_sharp dotted_I long sharp",
    ),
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

#[test]
fn a_certain_answer_is_the_measured_one() {
    let measured: Measured =
        serde_json::from_str(include_str!("cases/elastic_exclusions.json")).unwrap();
    let (mut certain, mut boxed, mut open) = (0, 0, 0);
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
            if has(&module, "box") {
                boxed += 1;
                continue;
            }
            if has(&module, "open") {
                open += 1;
                continue;
            }
            certain += 1;
            let environment = Environment {
                references: Vec::new(),
                boxes: Vec::new(),
                open: Vec::new(),
                pick: Some(Picks::First),
                exact: true,
                budget: None,
            };
            let alerts = evaluate(&made.module, &events, &environment)
                .unwrap_or_else(|_| panic!("{sent}: the evaluator lacks something"));
            let kept: Vec<String> = alerts
                .iter()
                .flat_map(|alert| &alert.rows)
                .flat_map(|row| row.behind.names())
                .collect();
            let gives: Vec<&String> = index
                .docs
                .iter()
                .map(|(id, _)| id)
                .filter(|id| !kept.contains(id))
                .collect();
            let measured: Option<Vec<&String>> = found.as_ref().map(|bits| {
                let bits = u128::from_str_radix(bits, 16).unwrap();
                index
                    .docs
                    .iter()
                    .enumerate()
                    .filter(|(n, _)| bits >> n & 1 == 1)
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
    assert_eq!((certain, boxed, open), (2002, 893, 481));
}
