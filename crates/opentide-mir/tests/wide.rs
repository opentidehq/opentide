//! Wide modules: many columns, keys and rows. Each check of one has to end in
//! time that grows about as its width does, and give the same answers as for a
//! narrow one. The limits are far above what that takes, and below what a look
//! at each name for each name takes in a debug build.

#![expect(
    clippy::unwrap_used,
    reason = "a module that does not load fails the test"
)]

use std::collections::BTreeSet;
use std::time::{Duration, Instant};

use opentide_mir::{Checked, Read, decides, lineage, provenance, read, reads};
use serde_json::{Value, json};

/// How long one width may take, all that is asked of it together.
const LIMIT: Duration = Duration::from_secs(20);

fn text_of(plans: &str) -> String {
    format!(r#"{{"mir":"1.0","language":"test","profile":"test/1","plans":{plans},"alert":null}}"#)
}

fn loaded(text: &str) -> Checked {
    match read(text) {
        Ok(module) => module,
        Err(problems) => panic!("{}", problems[0].says),
    }
}

fn made(plans: &Value) -> Checked {
    loaded(&text_of(&plans.to_string()))
}

fn source(name: &str) -> Value {
    json!({"node": "source", "name": name})
}

fn in_time(start: Instant, what: &str) {
    let took = start.elapsed();
    assert!(took < LIMIT, "{what} took {took:?}");
}

/// The one source read, its columns in order, and whether they are every
/// column but those.
fn one(of: Option<Vec<Read>>) -> (bool, Vec<String>) {
    let of = of.unwrap();
    assert_eq!(of.len(), 1);
    let columns = &of[0].columns;
    let mut names = columns.names.clone();
    names.sort();
    (columns.but, names)
}

fn sorted(of: impl Iterator<Item = String>) -> Vec<String> {
    of.collect::<BTreeSet<_>>().into_iter().collect()
}

fn words(of: &[&str]) -> Vec<String> {
    of.iter().map(|&s| s.to_owned()).collect()
}

#[test]
fn a_map_of_many_columns_reads_just_the_fields_it_names() {
    let width = 3000;
    let set: Vec<Value> = (0..width)
        .map(|i| json!([format!("c{i}"), {"field": format!("f{i}")}]))
        .collect();
    let plans = json!({"main": {"node": "map", "input": source("e"), "set": set}}).to_string();
    let start = Instant::now();
    let of = loaded(&text_of(&plans));
    let canonical = of.canonical_text();
    let fields = sorted((0..width).map(|i| format!("f{i}")));
    assert_eq!(one(decides(&of)), (false, fields.clone()));
    assert_eq!(one(lineage(&of, "c7")), (false, fields));
    let made = sorted((0..width).map(|i| format!("c{i}")));
    assert_eq!(one(reads(&of)), (true, made));
    let origins = provenance(&of, "main", &[]);
    assert_eq!(origins.len(), 1);
    assert_eq!(
        (origins[0].plan.as_str(), &origins[0].way[..]),
        ("main", &[0][..])
    );
    assert!(canonical.contains(r#"["c2999",{"field":"f2999"}]"#));
    in_time(start, "a wide map");
}

/// A `map` that sets a constant object with so many keys, and what is added at
/// the end of the object.
fn constant(width: usize, more: &str) -> String {
    let keys: Vec<String> = (0..width).map(|i| format!(r#""k{i}":{i}"#)).collect();
    text_of(&format!(
        r#"{{"main":{{"node":"map","input":{{"node":"source","name":"e"}},"set":[["c",{{"const":{{{}{more}}}}}]]}}}}"#,
        keys.join(",")
    ))
}

#[test]
fn a_constant_of_many_keys_is_read_and_written_in_their_order() {
    let width = 40_000;
    let text = constant(width, "");
    let start = Instant::now();
    let of = loaded(&text);
    let canonical = of.canonical_text();
    in_time(start, "a wide constant");
    let keys = sorted((0..width).map(|i| format!("k{i}")));
    let written: Vec<String> = keys
        .iter()
        .map(|key| format!(r#""{key}":{}"#, key.trim_start_matches('k')))
        .collect();
    assert!(canonical.contains(&format!(r#"{{"const":{{{}}}}}"#, written.join(","))));
}

#[test]
fn a_key_that_stands_twice_among_many_is_refused_where_it_does() {
    let width = 100_000;
    let text = constant(width, r#","k7":"again","k9":1"#);
    let start = Instant::now();
    let problems = read(&text).unwrap_err();
    in_time(start, "a repeated key");
    assert_eq!(problems[0].says, "this key stands twice");
    assert_eq!(problems[0].at, text.find(r#""again""#).unwrap());
}

#[test]
fn many_rows_beside_a_source_leave_it_the_one_origin() {
    let rows: Vec<String> = (0..100_000)
        .map(|i| format!(r#"[{{"const":{i}}}]"#))
        .collect();
    let text = text_of(&format!(
        r#"{{"main":{{"node":"union","inputs":[{{"node":"source","name":"e"}},{{"node":"values","columns":["c"],"rows":[{}]}}]}}}}"#,
        rows.join(",")
    ));
    let of = loaded(&text);
    let start = Instant::now();
    let origins = provenance(&of, "main", &[]);
    in_time(start, "the origins beside many rows");
    assert_eq!(origins.len(), 1);
    assert_eq!(
        (origins[0].plan.as_str(), &origins[0].way[..]),
        ("main", &[0][..])
    );
}

#[test]
fn a_name_that_is_asked_more_than_once_is_listed_once() {
    let of = made(&json!({"main": {"node": "map", "input": source("s"),
        "set": [["x", {"field": "b"}], ["y", {"field": "a"}], ["z", {"field": "b"}]]}}));
    assert_eq!(one(decides(&of)), (false, words(&["a", "b"])));
}

#[test]
fn what_two_refs_ask_is_put_together() {
    let side = |a: &str, b: &str| {
        json!({"node": "map", "input": {"node": "ref", "plan": "all"},
            "set": [["x", {"field": a}], ["y", {"field": b}]]})
    };
    let of = made(
        &json!({"main": {"node": "union", "inputs": [side("a", "b"), side("b", "c")]},
        "all": source("s")}),
    );
    // In both lists, in one of them, and in neither.
    assert_eq!(one(decides(&of)), (false, words(&["a", "b", "c"])));
}

#[test]
fn every_column_but_some_is_narrowed_by_what_is_read() {
    let side = |names: [&str; 2], fields: [&str; 2]| {
        json!({"node": "map", "input": {"node": "ref", "plan": "all"},
            "set": [[names[0], {"field": fields[0]}], [names[1], {"field": fields[1]}]]})
    };
    // Every column but those set, and those read: none is left out that is
    // read, and of two sides only what both leave out.
    let of = made(&json!({"main": {"node": "map", "input": source("s"),
        "set": [["a", {"field": "a"}], ["b", {"field": "a"}]]}}));
    assert_eq!(one(reads(&of)), (true, words(&["b"])));
    let of = made(&json!({"main": {"node": "union",
        "inputs": [side(["p", "q"], ["m", "m"]), side(["q", "r"], ["m", "m"])]},
        "all": source("s")}));
    assert_eq!(one(reads(&of)), (true, words(&["q"])));
    // One side leaves out what the other reads by name.
    let of = made(&json!({"main": {"node": "union",
        "inputs": [side(["p", "q"], ["m", "m"]), {"node": "filter",
            "input": {"node": "ref", "plan": "all"},
            "where": {"test": {"field": "p"}, "op": "eq", "values": [{"const": 1}], "missing": false}}]},
        "all": source("s")}));
    assert_eq!(one(reads(&of)), (true, words(&[])));
}

#[test]
fn a_renamed_column_of_a_join_is_read_by_its_own_name() {
    let of = made(&json!({"main": {"node": "map",
        "input": {"node": "join", "kind": "inner",
            "left": source("l"), "right": source("r"),
            "on": [[{"field": "u"}, {"field": "u"}]], "missing_key": "same",
            "clash": "right", "names": {"q": "q2", "v": "v2"}},
        "set": [["x", {"field": "q2"}], ["y", {"field": "w"}]]}}));
    let all = decides(&of).unwrap();
    let of_source = |name: &str| {
        let read = all.iter().find(|read| read.names == [name]).unwrap();
        sorted(read.columns.names.iter().cloned())
    };
    // The right may have a column `q2` of its own: it keeps that name.
    assert_eq!(of_source("r"), words(&["q", "q2", "u", "w"]));
    assert_eq!(of_source("l"), words(&["q2", "u", "w"]));
}

/// A `map` over a node that sets so many columns, each with this letter.
fn wide_map(input: &str, to: &str, from: &str, width: usize) -> String {
    let set: Vec<String> = (0..width)
        .map(|i| format!(r#"["{to}{i}",{{"field":"{from}{i}"}}]"#))
        .collect();
    format!(
        r#"{{"node":"map","input":{input},"set":[{}]}}"#,
        set.join(",")
    )
}

#[test]
fn two_wide_sides_of_one_plan_and_a_join_with_many_renames() {
    let width = 90_000;
    let all = r#"{"node":"ref","plan":"all"}"#;
    // One side leaves out the columns it sets, and the other all but the first.
    let (left, right) = (
        wide_map(all, "c", "f", width),
        wide_map(all, "c", "g", width - 1),
    );
    let two = text_of(&format!(
        r#"{{"main":{{"node":"union","inputs":[{left},{right}]}},"all":{{"node":"source","name":"s"}}}}"#
    ));
    // The rule that no two of them give one name looks at each for each.
    let many = 10_000;
    let names: Vec<String> = (0..many).map(|i| format!(r#""q{i}":"r{i}""#)).collect();
    let join = format!(
        r#"{{"node":"join","kind":"inner","left":{{"node":"source","name":"l"}},"right":{{"node":"source","name":"r"}},"on":[[{{"field":"u"}},{{"field":"u"}}]],"missing_key":"same","clash":"right","names":{{{}}}}}"#,
        names.join(",")
    );
    let renames = text_of(&format!(
        r#"{{"main":{}}}"#,
        wide_map(&join, "c", "r", many)
    ));
    let start = Instant::now();
    let of = loaded(&two);
    let left_out = sorted((0..width - 1).map(|i| format!("c{i}")));
    assert_eq!(one(reads(&of)), (true, left_out));
    let of = loaded(&renames);
    let read = decides(&of).unwrap();
    let renamed = read.iter().find(|read| read.names == ["r"]).unwrap();
    assert!(renamed.columns.names.iter().any(|name| name == "q9999"));
    in_time(start, "two wide sides and many renames");
}

#[test]
fn a_long_name_with_many_dots_is_asked_for_in_time() {
    let name = format!("{}z", "a.".repeat(10_000));
    let plans = json!({"main": {"node": "map", "input": source("e"),
        "set": [["c", {"field": name}]]}});
    let of = made(&plans);
    let start = Instant::now();
    let (but, names) = one(lineage(&of, "c"));
    in_time(start, "a long name");
    assert!(!but);
    assert_eq!(names.len(), 10_001);
}
